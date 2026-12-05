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
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b46e74b04b958b2e2220a0876a9d032a (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; haseq for Tm_refine_b46e74b04b958b2e2220a0876a9d032a
;;; Fact-ids: Name FStar.Classical.Sugar.exists_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fsti(66,21-66,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2))))
    :qid haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name FStar.Classical.Sugar.exists_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fsti(66,21-66,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fsti(66,21-66,40)
      (exists ((@x5 Term))
       (! (and
         (HasType @x5 @x3)
         ;; def=FStar.Classical.Sugar.fsti(66,36-66,39); use=FStar.Classical.Sugar.fsti(66,36-66,39)
         (Valid
          ;; def=FStar.Classical.Sugar.fsti(66,36-66,39); use=FStar.Classical.Sugar.fsti(66,36-66,39)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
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
;;; Fact-ids: Name FStar.Classical.Sugar.exists_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fsti(66,21-66,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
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
; universe local constant
(declare-fun uu___62 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (q: Prims.squash (exists (x: a). p x)).
;   (* - Could not prove post-condition *) exists (x: a). p x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let indefinite_description_tot0’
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
       (HasType @x0 (Tm_type uu___62))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___62))
       (HasType @x2 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___62 @x0 @x1)))
      ;; def=FStar.IndefiniteDescription.fsti(34,57-34,70); use=Pulse.C.Types.Scalar.fsti(151,59-151,60)
      (or
       label_1
       ;; def=FStar.IndefiniteDescription.fsti(34,57-34,70); use=Pulse.C.Types.Scalar.fsti(151,59-151,60)
       (exists ((@x3 Term))
        (! (and
          (HasType @x3 @x0)
          ;; def=FStar.IndefiniteDescription.fsti(34,67-34,70); use=Pulse.C.Types.Scalar.fsti(151,59-151,60)
          (Valid
           ;; def=FStar.IndefiniteDescription.fsti(34,67-34,70); use=Pulse.C.Types.Scalar.fsti(151,59-151,60)
           (ApplyTT @x1 @x3)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Scalar.indefinite_description_tot0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.full (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.null (Term Term) Term)
(declare-fun Pulse.C.Types.Base.null_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ptr (Term Term) Term)
(declare-fun Pulse.C.Types.Base.ptr_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ref (Term Term) Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
(declare-fun Pulse.C.Types.Scalar.mk_scalar (Term Term) Term)
(declare-fun Pulse.C.Types.Scalar.scalar (Term) Term)
(declare-fun Pulse.C.Types.Scalar.scalar_t (Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd (Term) Term)
(declare-fun Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf (Term Term Term) Term)
(declare-fun Tm_refine_f507d7736cb5cac1eb16032a71f8287a (Term Term) Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for Pulse.C.Types.Base.null
;;; Fact-ids: Name Pulse.C.Types.Base.null; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(113,4-113,8); use=Pulse.C.Types.Base.fsti(113,4-113,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.null @x0 @x1) (Pulse.C.Types.Base.null_gen U_zero @x0))
    :pattern ((Pulse.C.Types.Base.null @x0 @x1))
    :qid equation_Pulse.C.Types.Base.null))
  :named equation_Pulse.C.Types.Base.null))
; Equation for Pulse.C.Types.Base.ptr
;;; Fact-ids: Name Pulse.C.Types.Base.ptr; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-111,7); use=Pulse.C.Types.Base.fsti(111,4-111,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.ptr @x0 @x1) (Pulse.C.Types.Base.ptr_gen U_zero @x0))
    :pattern ((Pulse.C.Types.Base.ptr @x0 @x1))
    :qid equation_Pulse.C.Types.Base.ptr))
  :named equation_Pulse.C.Types.Base.ptr))
; Equation for Pulse.C.Types.Base.ref
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-116,7); use=Pulse.C.Types.Base.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.ref @x0 @x1) (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1))
    :pattern ((Pulse.C.Types.Base.ref @x0 @x1))
    :qid equation_Pulse.C.Types.Base.ref))
  :named equation_Pulse.C.Types.Base.ref))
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
; haseq for Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(27,40-27,52); use=Pulse.C.Types.Scalar.fsti(27,40-27,52)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Scalar.scalar_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0))))
    :qid haseqTm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
  :named haseqTm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
; haseq for Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2))))
    :qid haseqTm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named haseqTm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; haseq for Tm_refine_f507d7736cb5cac1eb16032a71f8287a
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Base.ptr @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1))))
    :qid haseqTm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named haseqTm_refine_f507d7736cb5cac1eb16032a71f8287a))
; haseq for Tm_refine_ffc00121b6541d95c2aa627eb583ffd5
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))))
    :qid haseqTm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named haseqTm_refine_ffc00121b6541d95c2aa627eb583ffd5))
; Lemma: Pulse.C.Types.Base.full_not_unknown
;;; Fact-ids: Name Pulse.C.Types.Base.full_not_unknown; Namespace Pulse.C.Types.Base
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      ;; def=Pulse.C.Types.Base.fsti(66,12-66,23); use=Pulse.C.Types.Base.fsti(66,12-66,23)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(66,12-66,23); use=Pulse.C.Types.Base.fsti(66,12-66,23)
       (Pulse.C.Types.Base.full @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Base.fsti(67,11-67,32); use=Pulse.C.Types.Base.fsti(67,11-67,32)
     (not
      ;; def=Pulse.C.Types.Base.fsti(67,14-67,31); use=Pulse.C.Types.Base.fsti(67,14-67,31)
      (= @x2 (Pulse.C.Types.Base.unknown @x0 @x1))))
    :pattern ((Pulse.C.Types.Base.full @x0 @x1 @x2))
    :qid lemma_Pulse.C.Types.Base.full_not_unknown))
  :named lemma_Pulse.C.Types.Base.full_not_unknown))
; Lemma: Pulse.C.Types.Base.mk_fraction_full
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction_full; Namespace Pulse.C.Types.Base
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      ;; def=Pulse.C.Types.Base.fsti(43,12-43,31); use=Pulse.C.Types.Base.fsti(43,12-43,31)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(43,12-43,31); use=Pulse.C.Types.Base.fsti(43,12-43,31)
       (Pulse.C.Types.Base.fractionable @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Base.fsti(44,11-44,39); use=Pulse.C.Types.Base.fsti(44,11-44,39)
     (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 (BoxReal 1.0)) @x2))
    :pattern ((Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 (BoxReal 1.0)))
    :qid lemma_Pulse.C.Types.Base.mk_fraction_full))
  :named lemma_Pulse.C.Types.Base.mk_fraction_full))
; Lemma: Pulse.C.Types.Scalar.mk_fraction_full_scalar
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_fraction_full_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 @x0))
     ;; def=Pulse.C.Types.Scalar.fsti(80,2-80,60); use=Pulse.C.Types.Scalar.fsti(80,2-80,60)
     (=
      (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x0)
       (Pulse.C.Types.Scalar.scalar @x0)
       (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
       (BoxReal 1.0))))
    :pattern ((Pulse.C.Types.Scalar.mk_scalar @x0 @x1))
    :qid lemma_Pulse.C.Types.Scalar.mk_fraction_full_scalar))
  :named lemma_Pulse.C.Types.Scalar.mk_fraction_full_scalar))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Less_Equals_Dot @x0 @x1))
     (<= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Less_Equals_Dot))
  :named primitive_FStar.Real.op_Less_Equals_Dot))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(27,40-27,52); use=Pulse.C.Types.Scalar.fsti(27,40-27,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x2))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Scalar.scalar_t @x2))
      ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(30,4-30,29)
      (Valid
       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(30,4-30,29)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Scalar.scalar_t @x2)
        (Pulse.C.Types.Scalar.scalar @x2)
        @x1))
      ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(31,4-31,21)
      (Valid
       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(31,4-31,21)
       (Pulse.C.Types.Base.full
        (Pulse.C.Types.Scalar.scalar_t @x2)
        (Pulse.C.Types.Scalar.scalar @x2)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x2)))
    :qid refinement_interpretation_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
  :named refinement_interpretation_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(40,21-40,53)
      (implies
       ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(40,21-40,31)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(40,21-40,31)
        (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
       ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(40,36-40,53)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(40,36-40,53)
        (Pulse.C.Types.Base.fractionable @x3 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named refinement_interpretation_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.ptr @x2 @x3))
      ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
      (not
       ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
       (= @x1 (Pulse.C.Types.Base.null @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named refinement_interpretation_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(59,21-59,38)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(59,21-59,38)
       (Pulse.C.Types.Base.fractionable @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_interpretation_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(27,40-27,52); use=Pulse.C.Types.Scalar.fsti(27,40-27,52)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
  :named refinement_kinding_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Less_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Less_Equals_Dot))
  :named typing_FStar.Real.op_Less_Equals_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.fractionable; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(36,4-36,16); use=Pulse.C.Types.Base.fsti(36,4-36,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0))
     (HasType (Pulse.C.Types.Base.fractionable @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.C.Types.Base.fractionable @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.fractionable))
  :named typing_Pulse.C.Types.Base.fractionable))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.full; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(51,4-51,8); use=Pulse.C.Types.Base.fsti(51,4-51,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0))
     (HasType (Pulse.C.Types.Base.full @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.C.Types.Base.full @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.full))
  :named typing_Pulse.C.Types.Base.full))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,4-38,15); use=Pulse.C.Types.Base.fsti(38,4-38,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(39,12-39,31)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(39,12-39,31)
       (Pulse.C.Types.Base.fractionable @x0 @x1 @x2))
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 @x0)
      (HasType @x3 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3)
      (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x3 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Base.mk_fraction))
  :named typing_Pulse.C.Types.Base.mk_fraction))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.null; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(113,4-113,8); use=Pulse.C.Types.Base.fsti(113,4-113,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.null @x0 @x1) (Pulse.C.Types.Base.ptr @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.null @x0 @x1))
    :qid typing_Pulse.C.Types.Base.null))
  :named typing_Pulse.C.Types.Base.null))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.null_gen; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(91,4-91,12); use=Pulse.C.Types.Base.fsti(91,4-91,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.C.Types.Base.null_gen @u0 @x1) (Pulse.C.Types.Base.ptr_gen @u0 @x1)))
    :pattern ((Pulse.C.Types.Base.null_gen @u0 @x1))
    :qid typing_Pulse.C.Types.Base.null_gen))
  :named typing_Pulse.C.Types.Base.null_gen))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ptr; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-111,7); use=Pulse.C.Types.Base.fsti(111,4-111,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.ptr @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ptr @x0 @x1))
    :qid typing_Pulse.C.Types.Base.ptr))
  :named typing_Pulse.C.Types.Base.ptr))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ptr_gen; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,4-89,11); use=Pulse.C.Types.Base.fsti(89,4-89,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.C.Types.Base.ptr_gen @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ptr_gen @u0 @x1))
    :qid typing_Pulse.C.Types.Base.ptr_gen))
  :named typing_Pulse.C.Types.Base.ptr_gen))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-116,7); use=Pulse.C.Types.Base.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType (Pulse.C.Types.Base.ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.ref @x0 @x1))
    :qid typing_Pulse.C.Types.Base.ref))
  :named typing_Pulse.C.Types.Base.ref))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.typedef; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(31,4-31,11); use=Pulse.C.Types.Base.fsti(31,4-31,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.C.Types.Base.typedef @x0) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Base.typedef @x0))
    :qid typing_Pulse.C.Types.Base.typedef))
  :named typing_Pulse.C.Types.Base.typedef))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,4-57,11); use=Pulse.C.Types.Base.fsti(57,4-57,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Base.typedef @x0)))
     (HasType
      (Pulse.C.Types.Base.unknown @x0 @x1)
      (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.unknown @x0 @x1))
    :qid typing_Pulse.C.Types.Base.unknown))
  :named typing_Pulse.C.Types.Base.unknown))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(27,4-27,13); use=Pulse.C.Types.Scalar.fsti(27,4-27,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 @x0))
     (HasType
      (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
      (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0)))
    :pattern ((Pulse.C.Types.Scalar.mk_scalar @x0 @x1))
    :qid typing_Pulse.C.Types.Scalar.mk_scalar))
  :named typing_Pulse.C.Types.Scalar.mk_scalar))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Scalar.scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(26,4-26,10); use=Pulse.C.Types.Scalar.fsti(26,4-26,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType
      (Pulse.C.Types.Scalar.scalar @x0)
      (Pulse.C.Types.Base.typedef (Pulse.C.Types.Scalar.scalar_t @x0))))
    :pattern ((Pulse.C.Types.Scalar.scalar @x0))
    :qid typing_Pulse.C.Types.Scalar.scalar))
  :named typing_Pulse.C.Types.Scalar.scalar))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Scalar.scalar_t; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(24,4-24,12); use=Pulse.C.Types.Scalar.fsti(24,4-24,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.C.Types.Scalar.scalar_t @x0) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.Scalar.scalar_t @x0))
    :qid typing_Pulse.C.Types.Scalar.scalar_t))
  :named typing_Pulse.C.Types.Scalar.scalar_t))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (v0: t)
;   (p: PulseCore.FractionalPermission.perm).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v0)
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(157,3-159,3): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(158,36-158,47)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(158,36-158,47)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(158,36-158,47)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x3)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; Encoding query formula : forall (t: Type0)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)).
;   exists (x: t) (p: PulseCore.FractionalPermission.perm).
;     v ==
;     Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar x)
;       p
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(166,11-166,124): check_return
; @Pulse.C.Types.Scalar.fsti(166,11-166,124): Tm_Return
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
      ;; def=Pulse.C.Types.Scalar.fsti(149,68-149,83); use=Pulse.C.Types.Scalar.fsti(166,11-166,38)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(149,68-149,83); use=Pulse.C.Types.Scalar.fsti(166,11-166,38)
       (exists ((@x4 Term))
        (! (and
          (HasType @x4 @x0)
          ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,11-166,38)
          (exists ((@x5 Term))
           (! (and
             (HasType @x5 PulseCore.FractionalPermission.perm)
             ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,11-166,38)
             (=
              (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
              (Pulse.C.Types.Base.mk_fraction
               (Pulse.C.Types.Scalar.scalar_t @x0)
               (Pulse.C.Types.Scalar.scalar @x0)
               (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
               @x5)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Scalar.read, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IndefiniteDescription.indefinite_description_tot (Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Scalar.indefinite_description_tot0 (Universe Term Term Term) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 (Universe Term Term) Term)
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.C.Types.Scalar.indefinite_description_tot0
;;; Fact-ids: Name Pulse.C.Types.Scalar.indefinite_description_tot0; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-149,31); use=Pulse.C.Types.Scalar.fsti(149,4-149,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.C.Types.Scalar.indefinite_description_tot0 @u0 @x1 @x2 @x3)
     (FStar.IndefiniteDescription.indefinite_description_tot @u0 @x1 @x2))
    :pattern ((Pulse.C.Types.Scalar.indefinite_description_tot0 @u0 @x1 @x2 @x3))
    :qid equation_Pulse.C.Types.Scalar.indefinite_description_tot0))
  :named equation_Pulse.C.Types.Scalar.indefinite_description_tot0))
; haseq for Tm_refine_6f7ed314c16302398e68803a14017f08
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1))))
    :qid haseqTm_refine_6f7ed314c16302398e68803a14017f08))
  :named haseqTm_refine_6f7ed314c16302398e68803a14017f08))
; haseq for Tm_refine_f5a229c2dd497717345c01ceaf80fbf2
;;; Fact-ids: Name FStar.Ghost.push_refinement; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Ghost.erased @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2))))
    :qid haseqTm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named haseqTm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
      ;; def=Prims.fst(632,63-632,76); use=Prims.fst(632,63-632,76)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 @x3)
         ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
         (Valid
          ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
          (ApplyTT @x1 @x4)))
        :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.push_refinement; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x4))
      ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
      (Valid
       ;; def=FStar.Ghost.fsti(111,55-111,67); use=FStar.Ghost.fsti(111,55-111,67)
       (ApplyTT @x3 (FStar.Ghost.reveal @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_interpretation_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.push_refinement; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(111,41-111,69); use=FStar.Ghost.fsti(111,41-111,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
  :named refinement_kinding_Tm_refine_f5a229c2dd497717345c01ceaf80fbf2))
; free var typing
;;; Fact-ids: Name FStar.IndefiniteDescription.indefinite_description_tot; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(34,4-34,30); use=FStar.IndefiniteDescription.fsti(34,4-34,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (HasType
      (FStar.IndefiniteDescription.indefinite_description_tot @u0 @x1 @x2)
      (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x2 @x1)))
    :pattern ((FStar.IndefiniteDescription.indefinite_description_tot @u0 @x1 @x2))
    :qid typing_FStar.IndefiniteDescription.indefinite_description_tot))
  :named typing_FStar.IndefiniteDescription.indefinite_description_tot))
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
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Scalar.indefinite_description_tot0; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-149,31); use=Pulse.C.Types.Scalar.fsti(149,4-149,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2)))
     (HasType
      (Pulse.C.Types.Scalar.indefinite_description_tot0 @u0 @x1 @x2 @x3)
      (Tm_refine_f5a229c2dd497717345c01ceaf80fbf2 @u0 @x2 @x1)))
    :pattern ((Pulse.C.Types.Scalar.indefinite_description_tot0 @u0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Scalar.indefinite_description_tot0))
  :named typing_Pulse.C.Types.Scalar.indefinite_description_tot0))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; Encoding query formula : forall (t: Type0)
;   (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p))
;   (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())).
;   (forall (p: PulseCore.FractionalPermission.perm).
;       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v0)) /\
;   (exists (x: PulseCore.FractionalPermission.perm).
;       v ==
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v0)
;         x)
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(167,10-167,129): check_return
; @Pulse.C.Types.Scalar.fsti(167,10-167,129): Tm_Return
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1)))
      ;; def=Pulse.C.Types.Scalar.fsti(149,68-149,83); use=Pulse.C.Types.Scalar.fsti(167,10-167,37)
      (and
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(167,71-167,82)
          (or
           label_1
           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(167,71-167,82)
           (Valid
            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(167,71-167,82)
            (Pulse.C.Types.Base.fractionable
             (Pulse.C.Types.Scalar.scalar_t @x0)
             (Pulse.C.Types.Scalar.scalar @x0)
             (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x4))))))
         :qid @query.1))
       ;; def=Pulse.C.Types.Scalar.fsti(149,68-149,83); use=Pulse.C.Types.Scalar.fsti(167,10-167,37)
       (or
        label_2
        ;; def=Pulse.C.Types.Scalar.fsti(149,68-149,83); use=Pulse.C.Types.Scalar.fsti(167,10-167,37)
        (exists ((@x6 Term))
         (! (and
           (HasType @x6 PulseCore.FractionalPermission.perm)
           ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
           (=
            (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
            (Pulse.C.Types.Base.mk_fraction
             (Pulse.C.Types.Scalar.scalar_t @x0)
             (Pulse.C.Types.Scalar.scalar @x0)
             (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x4))
             @x6)))
          :qid @query.2)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun Pulse.C.Types.Scalar.read_prf (Term Term Term) Term)
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p)).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v0)
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(169,27-169,33): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_rewrite
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_Rewrite
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_assert
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6)))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(169,37-169,48)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(169,37-169,48)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(169,37-169,48)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x4))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.pts_to (Term Term Term Term) Term)
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.pts_to; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(118,4-118,10); use=Pulse.C.Types.Base.fsti(118,4-118,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
      (HasType @x2 (Pulse.C.Types.Base.ref @x0 @x1))
      (HasType @x3 (FStar.Ghost.erased U_zero @x0)))
     (HasType (Pulse.C.Types.Base.pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.C.Types.Base.pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.C.Types.Base.pts_to))
  :named typing_Pulse.C.Types.Base.pts_to))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p)).
;   Pulse.C.Types.Base.pts_to r v ==
;   Pulse.C.Types.Base.pts_to r
;     (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v0)
;         p)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6)))
      ;; def=Pulse.C.Types.Scalar.fsti(169,11-169,33); use=Pulse.C.Types.Scalar.fsti(169,11-169,33)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(169,11-169,33); use=Pulse.C.Types.Scalar.fsti(169,11-169,33)
       (=
        (Pulse.C.Types.Base.pts_to
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x2
         @x1)
        (Pulse.C.Types.Base.pts_to
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x2
         (FStar.Ghost.hide
          U_zero
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x4))
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x6)))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p))
;   (__: Prims.unit) (v1: t) (__: Prims.squash (v1 == v0)).
;   Pulse.C.Types.Base.pts_to r
;     (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v0)
;         p) ==
;   Pulse.C.Types.Base.pts_to r v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       (HasType @x12 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x11 @x0 @x4)))
      ;; def=Pulse.C.Types.Scalar.fsti(171,11-171,88); use=Pulse.C.Types.Scalar.fsti(171,11-171,88)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(171,11-171,88); use=Pulse.C.Types.Scalar.fsti(171,11-171,88)
       (=
        (Pulse.C.Types.Base.pts_to
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x2
         (FStar.Ghost.hide
          U_zero
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x4))
           (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x6))))
        (Pulse.C.Types.Base.pts_to
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x2
         @x1))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p))
;   (__: Prims.unit) (v1: t) (__: Prims.squash (v1 == v0)) (__: Prims.unit) (v0: t)
;   (p: PulseCore.FractionalPermission.perm).
;   v ==
;   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v0)
;     p ==>
;   v0 == v1
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): check_return
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): Tm_Return
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_assert
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_assert
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       (HasType @x12 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x11 @x0 @x4))
       (HasType @x13 Prims.unit)
       (HasType @x14 @x0)
       (HasType @x15 PulseCore.FractionalPermission.perm)
       ;; def=Pulse.C.Types.Scalar.fsti(163,92-163,94); use=Pulse.C.Types.Scalar.fsti(163,92-163,94)
       (=
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
        (Pulse.C.Types.Base.mk_fraction
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x14)
         @x15)))
      ;; def=Pulse.C.Types.Scalar.fsti(163,142-163,144); use=Pulse.C.Types.Scalar.fsti(163,142-163,144)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(163,142-163,144); use=Pulse.C.Types.Scalar.fsti(163,142-163,144)
       (= @x14 @x11)))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p))
;   (__: Prims.unit) (v1: t) (__: Prims.squash (v1 == v0)) (__: Prims.unit) (__: t) (v0: t)
;   (p: PulseCore.FractionalPermission.perm).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v0)
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): check_return
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): Tm_Return
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_assert
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_assert
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       (HasType @x12 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x11 @x0 @x4))
       (HasType @x13 Prims.unit)
       (HasType @x14 @x0)
       (HasType @x15 @x0)
       (HasType @x16 PulseCore.FractionalPermission.perm))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(163,95-163,106)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(163,95-163,106)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(163,95-163,106)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x15)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0f61039b1c70f44558d6e961305c225 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_kinding_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
      (exists ((@x4 Term) (@x5 Term))
       (! (and
         (HasType @x4 @x2)
         (HasType @x5 PulseCore.FractionalPermission.perm)
         ;; def=Pulse.C.Types.Scalar.fsti(158,33-158,35); use=Pulse.C.Types.Scalar.fsti(158,33-158,35)
         (=
          (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
          (Pulse.C.Types.Base.mk_fraction
           (Pulse.C.Types.Scalar.scalar_t @x2)
           (Pulse.C.Types.Scalar.scalar @x2)
           (Pulse.C.Types.Scalar.mk_scalar @x2 @x4)
           @x5)))
        :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
  :named refinement_interpretation_Tm_refine_f0f61039b1c70f44558d6e961305c225))
; haseq for Tm_refine_f0f61039b1c70f44558d6e961305c225
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(158,14-158,75); use=Pulse.C.Types.Scalar.fsti(158,11-158,75)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))))
    :qid haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
  :named haseqTm_refine_f0f61039b1c70f44558d6e961305c225))
; p: perm -> Prims.GTot prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(166,59-166,60)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_da7a235f631ca343ea9ef08492697924))
(declare-fun Tm_abs_6badca04b96f88f856f91c90270add65 (Term Term Term) Term)
; typing_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))
    :qid typing_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named typing_Tm_abs_6badca04b96f88f856f91c90270add65))
; interpretation_Tm_abs_6badca04b96f88f856f91c90270add65
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
  :named interpretation_Tm_abs_6badca04b96f88f856f91c90270add65))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       PulseCore.FractionalPermission.perm
       (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2)))
     ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 PulseCore.FractionalPermission.perm)
        ;; def=Pulse.C.Types.Scalar.fsti(166,78-166,80); use=Pulse.C.Types.Scalar.fsti(166,78-166,80)
        (=
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
          @x3)))
       :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_6badca04b96f88f856f91c90270add65 @x0 @x1 @x2))))
    :qid l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))
  :named l_quant_interp_6f9763adadd9f78bb0ccec7f5b804768))

(declare-fun Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb (Term Term) Term)
; typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x0 @x1))
    :qid typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named typing_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
; interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(166,52-166,120); use=Pulse.C.Types.Scalar.fsti(166,52-166,120)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0)
     (Prims.l_Exists
      U_zero
      PulseCore.FractionalPermission.perm
      (Tm_abs_6badca04b96f88f856f91c90270add65 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
  :named interpretation_Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb))
(declare-fun Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_kinding_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        @x3
        (Tm_abs_0e00431e0e5f38e3b1a3b13794612ecb @x3 @x4)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named refinement_interpretation_Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
; haseq for Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(149,4-166,124); use=Pulse.C.Types.Scalar.fsti(166,11-166,124)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))
  :named haseqTm_refine_831fdb1d1e9c1eb7e11386619f3483c9))

(declare-fun Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 (Term Term Term) Term)
; typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x0 @x1 @x2))
    :qid typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named typing_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
; interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,70); use=Pulse.C.Types.Scalar.fsti(167,68-167,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x1) @x2)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 (FStar.Ghost.reveal U_zero @x1 @x3))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
  :named interpretation_Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469))
(declare-fun Tm_refine_a78add4c91209306fad4378b6bb5387e (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_kinding_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
      (=
       @x2
       (Pulse.C.Types.Scalar.indefinite_description_tot0
        U_zero
        PulseCore.FractionalPermission.perm
        (Tm_abs_0dc20d0f6e6f90d1ea8041cd0cf4b469 @x3 @x4 @x5)
        Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
  :named refinement_interpretation_Tm_refine_a78add4c91209306fad4378b6bb5387e))
; haseq for Tm_refine_a78add4c91209306fad4378b6bb5387e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(167,68-167,129); use=Pulse.C.Types.Scalar.fsti(167,10-167,129)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a78add4c91209306fad4378b6bb5387e @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
  :named haseqTm_refine_a78add4c91209306fad4378b6bb5387e))
(declare-fun Tm_refine_540717fd46c6790dcf9096a83f1246af (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_kinding_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 (FStar.Ghost.reveal U_zero @x2 @x3))
            (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
         ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
         (and
          ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x5 (FStar.Ghost.reveal U_zero @x2 @x3))
          ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
          (= @x6 (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x4))))
        :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
  :named refinement_interpretation_Tm_refine_540717fd46c6790dcf9096a83f1246af))
; haseq for Tm_refine_540717fd46c6790dcf9096a83f1246af
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(131,2-135,4); use=Pulse.C.Types.Scalar.fsti(168,10-168,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x1 @x2))))
    :qid haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
  :named haseqTm_refine_540717fd46c6790dcf9096a83f1246af))
(declare-fun Tm_refine_11afa4d0196a753eade8b38649c2070d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_kinding_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
      (=
       @x2
       (Pulse.C.Types.Scalar.read_prf
        @x3
        (FStar.Ghost.reveal U_zero @x3 @x4)
        (FStar.Ghost.reveal U_zero PulseCore.FractionalPermission.perm @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
  :named refinement_interpretation_Tm_refine_11afa4d0196a753eade8b38649c2070d))
; haseq for Tm_refine_11afa4d0196a753eade8b38649c2070d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(127,4-168,26); use=Pulse.C.Types.Scalar.fsti(166,39-168,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11afa4d0196a753eade8b38649c2070d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
  :named haseqTm_refine_11afa4d0196a753eade8b38649c2070d))
(declare-fun Tm_refine_84c2f85aae2f0672583402b82dbc7d25 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_kinding_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
      (= @x2 (FStar.Ghost.reveal U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named refinement_interpretation_Tm_refine_84c2f85aae2f0672583402b82dbc7d25))
; haseq for Tm_refine_84c2f85aae2f0672583402b82dbc7d25
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(75,7-169,87); use=Pulse.C.Types.Scalar.fsti(76,4-169,87)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x0 @x1 @x2))))
    :qid haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
  :named haseqTm_refine_84c2f85aae2f0672583402b82dbc7d25))
(declare-fun Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(163,14-163,147); use=Pulse.C.Types.Scalar.fsti(163,11-163,147)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
  :named refinement_kinding_Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(163,14-163,147); use=Pulse.C.Types.Scalar.fsti(163,11-163,147)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(163,14-163,147); use=Pulse.C.Types.Scalar.fsti(163,11-163,147)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x2)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          ;; def=Pulse.C.Types.Scalar.fsti(163,92-163,94); use=Pulse.C.Types.Scalar.fsti(163,92-163,94)
          (=
           (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x2) @x3)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x2)
            (Pulse.C.Types.Scalar.scalar @x2)
            (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
            @x6)))
         ;; def=Pulse.C.Types.Scalar.fsti(163,142-163,144); use=Pulse.C.Types.Scalar.fsti(163,142-163,144)
         (= @x5 @x4))
        :qid refinement_interpretation_Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
  :named refinement_interpretation_Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
; haseq for Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(163,14-163,147); use=Pulse.C.Types.Scalar.fsti(163,11-163,147)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x0 @x1 @x2))))
    :qid haseqTm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
  :named haseqTm_refine_7ce7d6d1c70c88b946707139f6e5a7f1))
; Encoding query formula : forall (t: Type0) (v: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t))
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__:
;   Prims.squash (exists (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p)) (v0: FStar.Ghost.erased t)
;   (__:
;   Prims.squash (v0 ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 t
;         (fun v0 ->
;             exists (p: PulseCore.FractionalPermission.perm).
;               v ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p)
;         ())) (p: FStar.Ghost.erased PulseCore.FractionalPermission.perm)
;   (__:
;   Prims.squash (p ==
;       Pulse.C.Types.Scalar.indefinite_description_tot0 PulseCore.FractionalPermission.perm
;         (fun p ->
;             v ==
;             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v0)
;               p)
;         ()))
;   (__:
;   _:
;   Prims.unit
;     { forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0')
;           p' ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0' == v0 /\ p' == p }) (__: Prims.squash (__ == Pulse.C.Types.Scalar.read_prf v0 p))
;   (__: Prims.unit) (v1: t) (__: Prims.squash (v1 == v0)) (__: Prims.unit) (__: t)
;   (__:
;   Prims.squash (forall (v0: t) (p: PulseCore.FractionalPermission.perm).
;         v ==
;         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;           (Pulse.C.Types.Scalar.mk_scalar v0)
;           p ==>
;         v0 == __)) (v0: t) (p: PulseCore.FractionalPermission.perm).
;   v ==
;   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v0)
;     p ==>
;   v0 == __
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): check_return
; @Pulse.C.Types.Scalar.fsti(172,2-172,4): Tm_Return
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): check_assert
; @Pulse.C.Types.Scalar.fsti(171,2-171,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(169,94-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): check_assert
; @Pulse.C.Types.Scalar.fsti(169,2-169,93): Tm_ProofHintWithBinders
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(167,130-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(166,125-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(165,1-172,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.read] (...)’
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
      (@x16 Term)
      (@x17 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
       (HasType
        @x2
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x3 (Tm_refine_f0f61039b1c70f44558d6e961305c225 @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero @x0))
       (HasType @x5 (Tm_refine_831fdb1d1e9c1eb7e11386619f3483c9 @x4 @x0 @x1))
       (HasType @x6 (FStar.Ghost.erased U_zero PulseCore.FractionalPermission.perm))
       (HasType @x7 (Tm_refine_a78add4c91209306fad4378b6bb5387e @x6 @x0 @x1 @x4))
       (HasType @x8 (Tm_refine_540717fd46c6790dcf9096a83f1246af @x0 @x4 @x6))
       (HasType @x9 (Tm_refine_11afa4d0196a753eade8b38649c2070d @x8 @x0 @x4 @x6))
       (HasType @x10 Prims.unit)
       (HasType @x11 @x0)
       (HasType @x12 (Tm_refine_84c2f85aae2f0672583402b82dbc7d25 @x11 @x0 @x4))
       (HasType @x13 Prims.unit)
       (HasType @x14 @x0)
       (HasType @x15 (Tm_refine_7ce7d6d1c70c88b946707139f6e5a7f1 @x0 @x1 @x14))
       (HasType @x16 @x0)
       (HasType @x17 PulseCore.FractionalPermission.perm)
       ;; def=Pulse.C.Types.Scalar.fsti(163,92-163,94); use=Pulse.C.Types.Scalar.fsti(163,92-163,94)
       (=
        (FStar.Ghost.reveal U_zero (Pulse.C.Types.Scalar.scalar_t @x0) @x1)
        (Pulse.C.Types.Base.mk_fraction
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x16)
         @x17)))
      ;; def=Pulse.C.Types.Scalar.fsti(163,142-163,144); use=Pulse.C.Types.Scalar.fsti(163,142-163,144)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(163,142-163,144); use=Pulse.C.Types.Scalar.fsti(163,142-163,144)
       (= @x16 @x14)))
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

; QUERY ID: (Pulse.C.Types.Scalar.read, 9)
; STATUS: unsat
