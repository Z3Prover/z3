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
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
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
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
(declare-fun uu___30 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type). (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let a_map’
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
      (HasType @x0 (Tm_type uu___30))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(7,34-7,37)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(7,34-7,37)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(7,34-7,37)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.a_map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___13 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type). (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let carrier’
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
      (HasType @x0 (Tm_type uu___13))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(8,23-8,26)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(8,23-8,26)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(8,23-8,26)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.carrier, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type). (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tab’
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
      (HasType @x0 (Tm_type uu___25))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(9,22-9,27)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(9,22-9,27)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(9,22-9,27)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.tab, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.contains (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.domain (Universe Term Term Term) Term)
(declare-fun FStar.Map.map_literal (Universe Term Term Term) Term)
(declare-fun FStar.Map.sel (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.t (Universe Term Term) Term)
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
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.Set.complement (Term Term) Term)
(declare-fun FStar.Set.empty (Term) Term)
(declare-fun FStar.Set.equal (Term Term Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.full_perm (Dummy_sort) Term)
(declare-fun Pulse.Lib.PCM.Fraction.fractional (Universe Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: k -> v
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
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
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; Equation for Pulse.Lib.GhostFractionalTable.full_perm
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_perm; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13); use=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13); use=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13)
     (Pulse.Lib.GhostFractionalTable.full_perm @u0)
     (BoxReal 1.0))
    :pattern
     (;; def=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13); use=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13)
      (Pulse.Lib.GhostFractionalTable.full_perm @u0))
    :qid equation_Pulse.Lib.GhostFractionalTable.full_perm))
  :named equation_Pulse.Lib.GhostFractionalTable.full_perm))
; Equation for Pulse.Lib.PCM.Fraction.fractional
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
     (FStar.Pervasives.Native.option
      @u0
      (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.fractional))
  :named equation_Pulse.Lib.PCM.Fraction.fractional))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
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
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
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
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; Lemma: FStar.Map.lemma_ContainsDom
;;; Fact-ids: Name FStar.Map.lemma_ContainsDom; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Map.fsti(148,33-148,68); use=FStar.Map.fsti(148,33-148,68)
     (=
      (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)
      (FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3))))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Map.lemma_ContainsDom))
  :named lemma_FStar.Map.lemma_ContainsDom))
; Lemma: FStar.Map.lemma_map_literal
;;; Fact-ids: Name FStar.Map.lemma_map_literal; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u0)))
     ;; def=FStar.Map.fsti(157,10-158,62); use=FStar.Map.fsti(157,10-158,62)
     (and
      ;; def=FStar.Map.fsti(157,11-157,85); use=FStar.Map.fsti(157,11-157,85)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.Map.fsti(157,56-157,84); use=FStar.Map.fsti(157,56-157,84)
         (=
          (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3) @x4)
          (ApplyTT @x3 @x4)))
        :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3) @x4))
        :qid lemma_FStar.Map.lemma_map_literal.1))
      ;; def=FStar.Map.fsti(158,11-158,61); use=FStar.Map.fsti(158,11-158,61)
      (=
       (FStar.Map.domain @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3))
       (FStar.Set.complement @x1 (FStar.Set.empty @x1)))))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Map.lemma_map_literal))
  :named lemma_FStar.Map.lemma_map_literal))
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
; Lemma: FStar.Set.lemma_equal_elim
;;; Fact-ids: Name FStar.Set.lemma_equal_elim; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
      (Valid
       ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
       (FStar.Set.equal @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(106,14-106,24); use=FStar.Set.fsti(106,14-106,24)
     (= @x1 @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_elim))
  :named lemma_FStar.Set.lemma_equal_elim))
; Lemma: FStar.Set.lemma_equal_intro
;;; Fact-ids: Name FStar.Set.lemma_equal_intro; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(100,15-100,46); use=FStar.Set.fsti(100,15-100,46)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(100,26-100,45); use=FStar.Set.fsti(100,26-100,45)
         (= (FStar.Set.mem @x0 @x3 @x1) (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.lemma_equal_intro.1)))
     ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
     (Valid
      ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_intro))
  :named lemma_FStar.Set.lemma_equal_intro))
; Lemma: FStar.Set.lemma_equal_refl
;;; Fact-ids: Name FStar.Set.lemma_equal_refl; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(110,14-110,24); use=FStar.Set.fsti(110,14-110,24)
      (= @x1 @x2))
     ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
     (Valid
      ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_refl))
  :named lemma_FStar.Set.lemma_equal_refl))
; Lemma: FStar.Set.mem_complement
;;; Fact-ids: Name FStar.Set.mem_complement; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(81,12-81,50); use=FStar.Set.fsti(81,12-81,50)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2))
      (Prims.op_Negation (FStar.Set.mem @x0 @x1 @x2))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2)))
    :qid lemma_FStar.Set.mem_complement))
  :named lemma_FStar.Set.mem_complement))
; Lemma: FStar.Set.mem_empty
;;; Fact-ids: Name FStar.Set.mem_empty; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (not (BoxBool_proj_0 (FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))
    :qid lemma_FStar.Set.mem_empty))
  :named lemma_FStar.Set.mem_empty))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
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
; free var typing
;;; Fact-ids: Name FStar.Map.contains; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(51,4-51,12); use=FStar.Map.fsti(51,4-51,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.contains @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.contains))
  :named typing_FStar.Map.contains))
; free var typing
;;; Fact-ids: Name FStar.Map.domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(48,4-48,10); use=FStar.Map.fsti(48,4-48,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.domain @u0 @x1 @x2 @x3) (FStar.Set.set @x1)))
    :pattern ((FStar.Map.domain @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.domain))
  :named typing_FStar.Map.domain))
; free var typing
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,4-81,15); use=FStar.Map.fsti(81,4-81,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u0)))
     (HasType (FStar.Map.map_literal @u0 @x1 @x2 @x3) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.map_literal))
  :named typing_FStar.Map.map_literal))
; free var typing
;;; Fact-ids: Name FStar.Map.sel; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(39,4-39,7); use=FStar.Map.fsti(39,4-39,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.sel @u0 @x1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.sel))
  :named typing_FStar.Map.sel))
; free var typing
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(35,4-35,5); use=FStar.Map.fsti(35,4-35,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)))
     (HasType (FStar.Map.t @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.Map.t @u0 @x1 @x2))
    :qid typing_FStar.Map.t))
  :named typing_FStar.Map.t))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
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
;;; Fact-ids: Name FStar.Set.complement; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(41,4-41,14); use=FStar.Set.fsti(41,4-41,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)))
     (HasType (FStar.Set.complement @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.complement @x0 @x1))
    :qid typing_FStar.Set.complement))
  :named typing_FStar.Set.complement))
; free var typing
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(33,4-33,9); use=FStar.Set.fsti(33,4-33,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.empty @x0) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid typing_FStar.Set.empty))
  :named typing_FStar.Set.empty))
; free var typing
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(24,4-24,9); use=FStar.Set.fsti(24,4-24,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid typing_FStar.Set.equal))
  :named typing_FStar.Set.equal))
; free var typing
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(29,4-29,7); use=FStar.Set.fsti(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_perm; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13); use=Pulse.Lib.GhostFractionalTable.fst(17,4-17,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.GhostFractionalTable.full_perm @u0) PulseCore.FractionalPermission.perm)
    :pattern ((Pulse.Lib.GhostFractionalTable.full_perm @u0))
    :qid typing_Pulse.Lib.GhostFractionalTable.full_perm))
  :named typing_Pulse.Lib.GhostFractionalTable.full_perm))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.PCM.Fraction.fractional @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.fractional))
  :named typing_Pulse.Lib.PCM.Fraction.fractional))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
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
(declare-fun uu___122 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; k: nat -> option (option a & perm)
(declare-fun Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 (Universe Term) Term)
; kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
  :named kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u2 @x3)))
    :qid Pulse.Lib.GhostFractionalTable_pre_typing_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
  :named Pulse.Lib.GhostFractionalTable_pre_typing_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
; interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u1 @x2))
     (and
      ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.nat)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option
           @u1
           (FStar.Pervasives.Native.tuple2
            @u1
            U_zero
            (FStar.Pervasives.Native.option @u1 @x2)
            PulseCore.FractionalPermission.perm))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u1 @x2)))
    :qid Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
  :named Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
(declare-fun Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d (Universe Term Term) Term)
; typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31); use=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u0 @x1 @x2)
     (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1))
    :pattern ((Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u0 @x1 @x2))
    :qid typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
  :named typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
; interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31); use=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u1 @x2 @x3) @x0)
     (let ((@lb4 (Prims.op_LessThan @x0 @x3)))
      (ite
       (= @lb4 (BoxBool true))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm
         (FStar.Pervasives.Native.None @u1 @x2)
         (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value))))))
    :pattern ((ApplyTT (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
  :named interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))


; Encoding query formula : forall (a: Type) (n: Prims.nat).
;   (* - Could not prove post-condition *)
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       (forall (any_result:
;           FStar.Map.t Prims.nat
;             (FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                   PulseCore.FractionalPermission.perm))).
;           FStar.Map.map_literal (fun k ->
;                 (match k < n with
;                   | true -> FStar.Pervasives.Native.None
;                   | _ ->
;                     FStar.Pervasives.Native.Some
;                     (FStar.Pervasives.Native.None,
;                     Pulse.Lib.GhostFractionalTable.full_perm))
;                 <:
;                 FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                     PulseCore.FractionalPermission.perm)) ==
;           any_result ==>
;           FStar.Set.equal (FStar.Map.domain (FStar.Map.map_literal (fun k ->
;                         (match k < n with
;                           | true -> FStar.Pervasives.Native.None
;                           | _ ->
;                             FStar.Pervasives.Native.Some
;                             (FStar.Pervasives.Native.None,
;                             Pulse.Lib.GhostFractionalTable.full_perm))
;                         <:
;                         FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                             PulseCore.FractionalPermission.perm))))
;             (FStar.Set.complement FStar.Set.empty)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_table_above’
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
      (and (HasType @x0 (Tm_type uu___122)) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type U_zero))
           ;; def=FStar.Map.fsti(81,18-81,19); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
           (= Prims.nat @x2))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType
               @x3
               (FStar.Map.t
                uu___122
                Prims.nat
                (FStar.Pervasives.Native.option
                 uu___122
                 (FStar.Pervasives.Native.tuple2
                  uu___122
                  U_zero
                  (FStar.Pervasives.Native.option uu___122 @x0)
                  PulseCore.FractionalPermission.perm))))
              ;; def=Pulse.Lib.GhostFractionalTable.fst(19,2-24,32); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
              (=
               (FStar.Map.map_literal
                uu___122
                Prims.nat
                (FStar.Pervasives.Native.option
                 uu___122
                 (FStar.Pervasives.Native.tuple2
                  uu___122
                  U_zero
                  (FStar.Pervasives.Native.option uu___122 @x0)
                  PulseCore.FractionalPermission.perm))
                (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d uu___122 @x0 @x1))
               @x3))
             ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
             (or
              label_2
              ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
              (Valid
               ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(20,2-24,32)
               (FStar.Set.equal
                Prims.nat
                (FStar.Map.domain
                 uu___122
                 Prims.nat
                 (Pulse.Lib.PCM.Fraction.fractional
                  uu___122
                  (FStar.Pervasives.Native.option uu___122 @x0))
                 (FStar.Map.map_literal
                  uu___122
                  Prims.nat
                  (FStar.Pervasives.Native.option
                   uu___122
                   (FStar.Pervasives.Native.tuple2
                    uu___122
                    U_zero
                    (FStar.Pervasives.Native.option uu___122 @x0)
                    PulseCore.FractionalPermission.perm))
                  (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d uu___122 @x0 @x1)))
                (FStar.Set.complement Prims.nat (FStar.Set.empty Prims.nat))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.full_table_above, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
; k: nat -> option (option a & perm)
(declare-fun Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 (Universe Term) Term)
; interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u1 @x2))
     (and
      ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.nat)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.Pervasives.Native.option
           @u1
           (FStar.Pervasives.Native.tuple2
            @u1
            U_zero
            (FStar.Pervasives.Native.option @u1 @x2)
            PulseCore.FractionalPermission.perm))))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u1 @x2)))
    :qid Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
  :named Pulse.Lib.GhostFractionalTable_interpretation_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
; kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(21,10-21,13); use=Pulse.Lib.GhostFractionalTable.fst(20,6-21,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
  :named kinding_Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___99 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_9627eda3579e7fb5998909fcc3eab977 (Universe Term Term Term Term) Term)
; typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13); use=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1))
    :pattern ((Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
  :named typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
; interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13); use=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u1 @x2 @x3 @x4 @x5) @x0)
     (let ((@lb6 (Prims.op_Equality Prims.nat @x0 @x5)))
      (ite
       (= @lb6 (BoxBool true))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm
         @x3
         @x4))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)))))
    :pattern ((ApplyTT (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
  :named interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977))




; Encoding query formula : forall (a: Type)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (r: FStar.Pervasives.Native.option a).
;   (* - Could not prove post-condition *)
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       (forall (k: Prims.nat). (* - Could not prove post-condition *) Prims.hasEq Prims.nat) /\
;       (forall (any_result:
;           (_: Prims.nat
;               -> FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                     PulseCore.FractionalPermission.perm))).
;           (fun k ->
;               (match k = i with
;                 | true -> FStar.Pervasives.Native.Some (r, f)
;                 | _ -> FStar.Pervasives.Native.None)
;               <:
;               FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                   PulseCore.FractionalPermission.perm)) ==
;           any_result ==>
;           (forall (any_result:
;               FStar.Map.t Prims.nat
;                 (FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                       PulseCore.FractionalPermission.perm))).
;               FStar.Map.map_literal (fun k ->
;                     (match k = i with
;                       | true -> FStar.Pervasives.Native.Some (r, f)
;                       | _ -> FStar.Pervasives.Native.None)
;                     <:
;                     FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                         PulseCore.FractionalPermission.perm)) ==
;               any_result ==>
;               FStar.Set.equal (FStar.Map.domain (FStar.Map.map_literal (fun k ->
;                             (match k = i with
;                               | true -> FStar.Pervasives.Native.Some (r, f)
;                               | _ -> FStar.Pervasives.Native.None)
;                             <:
;                             FStar.Pervasives.Native.option (FStar.Pervasives.Native.option a &
;                                 PulseCore.FractionalPermission.perm))))
;                 (FStar.Set.complement FStar.Set.empty))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let singleton’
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
       (HasType @x1 Prims.nat)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (FStar.Pervasives.Native.option uu___99 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(29,10-29,13)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(29,10-29,13)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(29,10-29,13)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_type U_zero))
           ;; def=FStar.Map.fsti(81,18-81,19); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
           (= Prims.nat @x4))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
          (and
           ;; def=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 Prims.nat)
              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(30,7-30,8)
              (or
               label_2
               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(30,7-30,8)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(30,7-30,8)
                (Prims.hasEq U_zero Prims.nat))))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 uu___99 @x0))
               ;; def=FStar.Map.fsti(81,39-81,40); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
               (= (Tm_abs_9627eda3579e7fb5998909fcc3eab977 uu___99 @x0 @x3 @x2 @x1) @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Map.t
                    uu___99
                    Prims.nat
                    (FStar.Pervasives.Native.option
                     uu___99
                     (FStar.Pervasives.Native.tuple2
                      uu___99
                      U_zero
                      (FStar.Pervasives.Native.option uu___99 @x0)
                      PulseCore.FractionalPermission.perm))))
                  ;; def=Pulse.Lib.GhostFractionalTable.fst(27,2-32,14); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
                  (=
                   (FStar.Map.map_literal
                    uu___99
                    Prims.nat
                    (FStar.Pervasives.Native.option
                     uu___99
                     (FStar.Pervasives.Native.tuple2
                      uu___99
                      U_zero
                      (FStar.Pervasives.Native.option uu___99 @x0)
                      PulseCore.FractionalPermission.perm))
                    (Tm_abs_9627eda3579e7fb5998909fcc3eab977 uu___99 @x0 @x3 @x2 @x1))
                   @x6))
                 ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
                 (or
                  label_3
                  ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
                  (Valid
                   ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(28,2-32,14)
                   (FStar.Set.equal
                    Prims.nat
                    (FStar.Map.domain
                     uu___99
                     Prims.nat
                     (Pulse.Lib.PCM.Fraction.fractional
                      uu___99
                      (FStar.Pervasives.Native.option uu___99 @x0))
                     (FStar.Map.map_literal
                      uu___99
                      Prims.nat
                      (FStar.Pervasives.Native.option
                       uu___99
                       (FStar.Pervasives.Native.tuple2
                        uu___99
                        U_zero
                        (FStar.Pervasives.Native.option uu___99 @x0)
                        PulseCore.FractionalPermission.perm))
                      (Tm_abs_9627eda3579e7fb5998909fcc3eab977 uu___99 @x0 @x3 @x2 @x1)))
                    (FStar.Set.complement Prims.nat (FStar.Set.empty Prims.nat))))))
                :qid @query.4)))
             :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Map.const (Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun FStar.Real.one (Dummy_sort) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.a_map (Universe Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.tab (Universe Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.table (Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.gref (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.Fraction.pcm_frac (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Map.composable_maps (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.composable_maps@tok (Universe) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.PCM.Map.composable_maps_assoc_l (Universe Term Term Term Term Term Term) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.PCM.Map.composable_maps_assoc_r (Universe Term Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.compose_maps (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.compose_maps@tok (Universe) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.PCM.Map.compose_maps_comm (Universe Term Term Term Term Term) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.PCM.Map.is_unit (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.map (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.pcm__map_of_pcm (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.pointwise (Universe Term Term Term) Term)
(declare-fun Tm_abs_07d5acbc985147da0cee56f1b0e3f91c (Universe Term) Term)
(declare-fun Tm_abs_3a882e0b9a511731566eadc7c2452ca9 (Universe Term Term Term) Term)
(declare-fun Tm_abs_43c5177ce3096e0544b68d2137673a75 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_441c033ac1ba396856ad0a4e5158be34 (Term Term Universe Term Term Term) Term)
(declare-fun Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac (Universe Term) Term)
(declare-fun Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 (Universe Term) Term)
(declare-fun Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc (Universe Term Term Term) Term)
(declare-fun Tm_abs_b9c95d1be39a335c721f0cbddd70465a (Universe Term Term Term) Term)
(declare-fun Tm_abs_c0f00936dc2bba6ae112272ee018b263 (Universe Term) Term)
(declare-fun Tm_abs_c87be6537035f45b2fb24d3ce74f635c (Universe Term Term Term) Term)
(declare-fun Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 (Universe Term) Term)
(declare-fun Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc (Universe Term Term Term) Term)
(declare-fun Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 (Universe Term) Term)
; p: FStar.PCM.pcm a -> m0: map k a -> m1: map k a {composable_maps p m0 m1} -> map k a
(declare-fun Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc (Universe) Term)
; _: fractional a -> Prims.prop
(declare-fun Tm_arrow_261547a6f0b679477df69b0d911435bb (Universe Term) Term)
; FStar.PCM.symrel (fractional a)
(declare-fun Tm_arrow_31405862dd3da9cd5a37802606b83bf1 (Universe) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; p: FStar.PCM.pcm a -> m0: map k a -> m1: map k a -> Prims.prop
(declare-fun Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; f0: fractional a -> f1: fractional a {composable f0 f1} -> fractional a
(declare-fun Tm_arrow_68eb49983b98293f29fd2345005573ce (Universe) Term)
; m: map k a -> Prims.prop
(declare-fun Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 (Universe Term Term) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; f0: fractional a -> f1: fractional a -> Prims.prop
(declare-fun Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 (Universe Term) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_a423178f66df7d3425e096326839d148 (Universe Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b (Universe Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_0cf554ad2693856a31c74498aadb5498))
  :named @kick_partial_app_0cf554ad2693856a31c74498aadb5498))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid @kick_partial_app_17690559cc635d203599e7fd8dc73759))
  :named @kick_partial_app_17690559cc635d203599e7fd8dc73759))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pcm'_map_of_pcm; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.compose_maps@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_1874a921b1d53a62c027fd99e55a336f))
  :named @kick_partial_app_1874a921b1d53a62c027fd99e55a336f))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_2870b230c3e9534d3ffbcbc3038ff224))
  :named @kick_partial_app_2870b230c3e9534d3ffbcbc3038ff224))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_66b2140d510f72a07e9ec3f7a27b6a4c))
  :named @kick_partial_app_66b2140d510f72a07e9ec3f7a27b6a4c))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_76a6535d8b431bb9c0bfc4070ef29b2f))
  :named @kick_partial_app_76a6535d8b431bb9c0bfc4070ef29b2f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_8daec4d9048149db5ac340660c253284))
  :named @kick_partial_app_8daec4d9048149db5ac340660c253284))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_aee537126468f833ff30cc07777b2d2f))
  :named @kick_partial_app_aee537126468f833ff30cc07777b2d2f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pcm'_map_of_pcm; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.composable_maps@tok @u0) @x1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_bd2626d29a8f0d7d60e227cc85364d6f))
  :named @kick_partial_app_bd2626d29a8f0d7d60e227cc85364d6f))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_c47223e36b40836cca605081a803a33d))
  :named @kick_partial_app_c47223e36b40836cca605081a803a33d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd_none; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_cb1cbee44e57365265c000845f29d42b))
  :named @kick_partial_app_cb1cbee44e57365265c000845f29d42b))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_fc64bb5c90d31585f7afa197896ff293))
  :named @kick_partial_app_fc64bb5c90d31585f7afa197896ff293))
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
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType
          (ApplyTT @x0 @x2)
          (FStar.PCM.symrel @u1 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Tm_refine_a423178f66df7d3425e096326839d148 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.2))
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
; interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc @u1))
     (and
      ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2))
          (HasType @x5 (Pulse.Lib.PCM.Map.map @u1 @x3 @x2))
          (HasType @x6 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u1 @x2 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (Pulse.Lib.PCM.Map.map @u1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc.2))
      ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.eqtype))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc.3))
      ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc.4))
      ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2))
          (HasType @x5 (Pulse.Lib.PCM.Map.map @u1 @x3 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc @u1)))
    :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc))
  :named Pulse.Lib.PCM.Map_interpretation_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc))
; interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 @u1))
     (and
      ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2))
          (HasType @x5 (Pulse.Lib.PCM.Map.map @u1 @x3 @x2))
          (HasType @x6 (Pulse.Lib.PCM.Map.map @u1 @x3 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30.2))
      ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.eqtype))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30.3))
      ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30.4))
      ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (FStar.PCM.pcm @u1 @x2))
          (HasType @x5 (Pulse.Lib.PCM.Map.map @u1 @x3 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 @u1)))
    :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30))
  :named Pulse.Lib.PCM.Map_interpretation_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30))
; interpretation_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(136,9-136,18); use=Pulse.Lib.PCM.Map.fst(164,7-169,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 @u1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.PCM.Map.fst(136,9-136,18); use=Pulse.Lib.PCM.Map.fst(164,7-169,59)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Pulse.Lib.PCM.Map.map @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 @u1 @x2 @x3)))
    :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94))
  :named Pulse.Lib.PCM.Map_interpretation_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
; Equation for Pulse.Lib.PCM.Map.composable_maps
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall U_zero @x2 (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x2 @u0 @x1 @x3 @x4 @x5)))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_Pulse.Lib.PCM.Map.composable_maps))
  :named defn_equation_Pulse.Lib.PCM.Map.composable_maps))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for FStar.Real.one
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
     (FStar.Real.one @u0)
     (BoxReal 1.0))
    :pattern
     (;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
      (FStar.Real.one @u0))
    :qid equation_FStar.Real.one))
  :named equation_FStar.Real.one))
; Equation for Pulse.Lib.GhostFractionalTable.a_map
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.a_map; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-7,9); use=Pulse.Lib.GhostFractionalTable.fst(7,4-7,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.a_map @u0 @x1)
     (Pulse.Lib.PCM.Map.pointwise
      @u0
      (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))
      Prims.nat
      (Pulse.Lib.PCM.Fraction.pcm_frac @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Pulse.Lib.GhostFractionalTable.a_map @u0 @x1))
    :qid equation_Pulse.Lib.GhostFractionalTable.a_map))
  :named equation_Pulse.Lib.GhostFractionalTable.a_map))
; Equation for Pulse.Lib.GhostFractionalTable.tab
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.tab; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(9,4-9,7); use=Pulse.Lib.GhostFractionalTable.fst(9,4-9,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.tab @u0 @x1)
     (Pulse.Lib.GhostPCMReference.gref
      @u0
      (Pulse.Lib.PCM.Map.map
       @u0
       Prims.nat
       (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      (Pulse.Lib.GhostFractionalTable.a_map @u0 @x1)))
    :pattern ((Pulse.Lib.GhostFractionalTable.tab @u0 @x1))
    :qid equation_Pulse.Lib.GhostFractionalTable.tab))
  :named equation_Pulse.Lib.GhostFractionalTable.tab))
; Equation for Pulse.Lib.GhostFractionalTable.table
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.table; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(11,4-11,9); use=Pulse.Lib.GhostFractionalTable.fst(11,4-11,9)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.table @x0)
     (FStar.Ghost.erased U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0)))
    :pattern ((Pulse.Lib.GhostFractionalTable.table @x0))
    :qid equation_Pulse.Lib.GhostFractionalTable.table))
  :named equation_Pulse.Lib.GhostFractionalTable.table))
; Equation for Pulse.Lib.GhostPCMReference.ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2)
     Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; Equation for Pulse.Lib.GhostPCMReference.gref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2)
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.gref))
  :named equation_Pulse.Lib.GhostPCMReference.gref))
; Equation for Pulse.Lib.PCM.Fraction.composable
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.composable))
  :named equation_Pulse.Lib.PCM.Fraction.composable))
; Equation for Pulse.Lib.PCM.Fraction.compose
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          @x2
          @x3)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (FStar.Pervasives.Native.Some
          @u0
          (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           U_zero
           @x1
           PulseCore.FractionalPermission.perm
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))))
         Tm_unit)))))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Fraction.compose))
  :named equation_Pulse.Lib.PCM.Fraction.compose))
; Equation for Pulse.Lib.PCM.Fraction.pcm_frac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
      (FStar.PCM.Mkpcm_
       @u0
       (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
       (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1)
       (FStar.Pervasives.Native.None
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
      (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1)
      (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1)
      (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1)
      (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u0 @x1)
      (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named equation_Pulse.Lib.PCM.Fraction.pcm_frac))
; Equation for Pulse.Lib.PCM.Map.composable_maps
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.PCM.Map.fst(44,4-44,54); use=Pulse.Lib.PCM.Map.fst(44,4-44,54)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=Pulse.Lib.PCM.Map.fst(44,14-44,54); use=Pulse.Lib.PCM.Map.fst(44,14-44,54)
        (Valid
         ;; def=Pulse.Lib.PCM.Map.fst(44,14-44,54); use=Pulse.Lib.PCM.Map.fst(44,14-44,54)
         (FStar.PCM.composable
          @u0
          @x1
          @x3
          (FStar.Map.sel @u0 @x2 @x1 @x4 @x6)
          (FStar.Map.sel @u0 @x2 @x1 @x5 @x6))))
       :qid equation_Pulse.Lib.PCM.Map.composable_maps.1)))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.PCM.Map.composable_maps))
  :named equation_Pulse.Lib.PCM.Map.composable_maps))
; Equation for Pulse.Lib.PCM.Map.compose_maps
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,4-47,16); use=Pulse.Lib.PCM.Map.fst(47,4-47,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Map.map_literal
      @u0
      @x2
      @x1
      (Tm_abs_441c033ac1ba396856ad0a4e5158be34 @x2 @x1 @u0 @x3 @x4 @x5)))
    :pattern ((Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.PCM.Map.compose_maps))
  :named equation_Pulse.Lib.PCM.Map.compose_maps))
; Equation for Pulse.Lib.PCM.Map.map
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(33,4-33,7); use=Pulse.Lib.PCM.Map.fst(33,4-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.Map.map @u0 @x1 @x2)
     (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.Map.map @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.Map.map))
  :named equation_Pulse.Lib.PCM.Map.map))
; Equation for Pulse.Lib.PCM.Map.pcm'_map_of_pcm
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pcm'_map_of_pcm; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(135,4-135,19); use=Pulse.Lib.PCM.Map.fst(135,4-135,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Map.pcm__map_of_pcm @u0 @x1 @x2 @x3)
     (FStar.PCM.Mkpcm_
      @u0
      (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.composable_maps@tok @u0) @x1) @x2) @x3)
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.compose_maps@tok @u0) @x1) @x2) @x3)
      (FStar.Map.const
       @u0
       @x2
       @x1
       (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x3)))))
    :pattern ((Pulse.Lib.PCM.Map.pcm__map_of_pcm @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Map.pcm__map_of_pcm))
  :named equation_Pulse.Lib.PCM.Map.pcm__map_of_pcm))
; Equation for Pulse.Lib.PCM.Map.pointwise
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(161,4-161,13); use=Pulse.Lib.PCM.Map.fst(161,4-161,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Map.pointwise @u0 @x1 @x2 @x3)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)
      (Pulse.Lib.PCM.Map.pcm__map_of_pcm @u0 @x1 @x2 @x3)
      (Tm_abs_3a882e0b9a511731566eadc7c2452ca9 @u0 @x2 @x1 @x3)
      (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u0 @x2 @x1 @x3)
      (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u0 @x2 @x1 @x3)
      (Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc @u0 @x2 @x1 @x3)
      (Tm_abs_c87be6537035f45b2fb24d3ce74f635c @u0 @x2 @x1 @x3)))
    :pattern ((Pulse.Lib.PCM.Map.pointwise @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Map.pointwise))
  :named equation_Pulse.Lib.PCM.Map.pointwise))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.composable@tok @u0)
     (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.composable))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.composable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.compose@tok @u0)
     (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.compose))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.compose))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Map.composable_maps@tok @u0)
     (Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 @u0))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Map.composable_maps))
  :named function_token_typing_Pulse.Lib.PCM.Map.composable_maps))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,4-47,16); use=Pulse.Lib.PCM.Map.fst(47,4-47,16)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Map.compose_maps@tok @u0)
     (Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc @u0))
    :pattern ((Pulse.Lib.PCM.Map.compose_maps@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Map.compose_maps))
  :named function_token_typing_Pulse.Lib.PCM.Map.compose_maps))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
; haseq for Tm_refine_64292ef4ce34e08d66dbf7b60ee51505
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(50,17-50,57); use=Pulse.Lib.PCM.Map.fst(50,17-50,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_64292ef4ce34e08d66dbf7b60ee51505))
  :named haseqTm_refine_64292ef4ce34e08d66dbf7b60ee51505))
; haseq for Tm_refine_a423178f66df7d3425e096326839d148
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2))))
    :qid haseqTm_refine_a423178f66df7d3425e096326839d148))
  :named haseqTm_refine_a423178f66df7d3425e096326839d148))
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Map.t @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2))))
    :qid haseqTm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named haseqTm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; interpretation_Tm_abs_3a882e0b9a511731566eadc7c2452ca9
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(165,28-165,53); use=Pulse.Lib.PCM.Map.fst(165,28-165,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_3a882e0b9a511731566eadc7c2452ca9 @u2 @x3 @x4 @x5) @x0) @x1)
     (Pulse.Lib.PCM.Map.compose_maps_comm @u2 @x3 @x4 @x5 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_3a882e0b9a511731566eadc7c2452ca9 @u2 @x3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_3a882e0b9a511731566eadc7c2452ca9))
  :named interpretation_Tm_abs_3a882e0b9a511731566eadc7c2452ca9))
; interpretation_Tm_abs_43c5177ce3096e0544b68d2137673a75
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(44,4-44,54); use=Pulse.Lib.PCM.Map.fst(44,4-44,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (FStar.PCM.composable
      @u2
      @x3
      @x4
      (FStar.Map.sel @u2 @x1 @x3 @x5 @x0)
      (FStar.Map.sel @u2 @x1 @x3 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_43c5177ce3096e0544b68d2137673a75))
  :named interpretation_Tm_abs_43c5177ce3096e0544b68d2137673a75))
; interpretation_Tm_abs_441c033ac1ba396856ad0a4e5158be34
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(53,23-53,55); use=Pulse.Lib.PCM.Map.fst(53,23-53,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_441c033ac1ba396856ad0a4e5158be34 @x1 @x2 @u3 @x4 @x5 @x6) @x0)
     (FStar.PCM.op
      @u3
      @x2
      @x4
      (FStar.Map.sel @u3 @x1 @x2 @x5 @x0)
      (FStar.Map.sel @u3 @x1 @x2 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_441c033ac1ba396856ad0a4e5158be34 @x1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_441c033ac1ba396856ad0a4e5158be34))
  :named interpretation_Tm_abs_441c033ac1ba396856ad0a4e5158be34))
; interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0))
    :qid interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(46,22-46,24); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
  :named interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
; interpretation_Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(168,27-168,38); use=Pulse.Lib.PCM.Map.fst(168,27-168,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc @u1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.PCM.Map.is_unit @u1 @x2 @x3 @x4 @x0))
    :pattern ((ApplyTT (Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc))
  :named interpretation_Tm_abs_b1a4f99cbefdea4c116b471e7d6334dc))
; interpretation_Tm_abs_b9c95d1be39a335c721f0cbddd70465a
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(167,34-167,68); use=Pulse.Lib.PCM.Map.fst(167,34-167,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u3 @x4 @x5 @x6) @x0) @x1)
      @x2)
     (Pulse.Lib.PCM.Map.composable_maps_assoc_r @u3 @x4 @x5 @x6 @x0 @x1 @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u3 @x4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_b9c95d1be39a335c721f0cbddd70465a))
  :named interpretation_Tm_abs_b9c95d1be39a335c721f0cbddd70465a))
; interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          @x0
          @x1)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       Prims.l_True
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        Prims.l_True
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (Prims.l_and
          (Prims.eq2
           @u2
           @x3
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
          (FStar.Real.op_Less_Equals_Dot
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
           (FStar.Real.one Dummy_value)))
         Tm_unit)))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
; interpretation_Tm_abs_c87be6537035f45b2fb24d3ce74f635c
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_c87be6537035f45b2fb24d3ce74f635c @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero @x2 (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x2 @u1 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_c87be6537035f45b2fb24d3ce74f635c @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_c87be6537035f45b2fb24d3ce74f635c))
  :named interpretation_Tm_abs_c87be6537035f45b2fb24d3ce74f635c))
; interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; interpretation_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x1 @u2 @x3 @x4 @x5) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4)
      (FStar.Map.sel @u2 @x1 @x3 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640))
  :named interpretation_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640))
; interpretation_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(166,32-166,66); use=Pulse.Lib.PCM.Map.fst(166,32-166,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u3 @x4 @x5 @x6) @x0) @x1)
      @x2)
     (Pulse.Lib.PCM.Map.composable_maps_assoc_l @u3 @x4 @x5 @x6 @x0 @x1 @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u3 @x4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc))
  :named interpretation_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc))
; interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
; kinding_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,28-50,57); use=Pulse.Lib.PCM.Map.fst(47,21-51,11)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc))
  :named kinding_Tm_arrow_0748c4a97ff35f5d8e6e17247b3882bc))
; kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(40,24-42,35); use=Pulse.Lib.PCM.Map.fst(39,24-43,8)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30))
  :named kinding_Tm_arrow_3ec122c2f600f4aa3133875f23b9ce30))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; kinding_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(136,9-136,18); use=Pulse.Lib.PCM.Map.fst(164,7-169,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94))
  :named kinding_Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero @x0 (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x0 @u1 @x2 @x3 @x4)))
     ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 @x0)
        ;; def=Pulse.Lib.PCM.Map.fst(169,36-169,58); use=Pulse.Lib.PCM.Map.fst(169,36-169,58)
        (Valid
         ;; def=Pulse.Lib.PCM.Map.fst(169,36-169,58); use=Pulse.Lib.PCM.Map.fst(169,36-169,58)
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u1) @x2) @x3)
          (FStar.Map.sel @u1 @x0 @x2 @x4 @x5))))
       :qid l_quant_interp_5b0c0f2c384a666ad1860fe8942ae7a1.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero @x0 (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x0 @u1 @x2 @x3 @x4))))
    :qid l_quant_interp_5b0c0f2c384a666ad1860fe8942ae7a1))
  :named l_quant_interp_5b0c0f2c384a666ad1860fe8942ae7a1))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(44,4-44,54); use=Pulse.Lib.PCM.Map.fst(44,4-44,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero @x0 (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x0 @u1 @x2 @x3 @x4 @x5)))
     ;; def=Pulse.Lib.PCM.Map.fst(44,4-44,54); use=Pulse.Lib.PCM.Map.fst(44,4-44,54)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x0)
        ;; def=Pulse.Lib.PCM.Map.fst(44,14-44,54); use=Pulse.Lib.PCM.Map.fst(44,14-44,54)
        (Valid
         ;; def=Pulse.Lib.PCM.Map.fst(44,14-44,54); use=Pulse.Lib.PCM.Map.fst(44,14-44,54)
         (FStar.PCM.composable
          @u1
          @x2
          @x3
          (FStar.Map.sel @u1 @x0 @x2 @x4 @x6)
          (FStar.Map.sel @u1 @x0 @x2 @x5 @x6))))
       :qid l_quant_interp_f5d2c0ce972ce5e7fad438bc83afecb1.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero @x0 (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x0 @u1 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_f5d2c0ce972ce5e7fad438bc83afecb1))
  :named l_quant_interp_f5d2c0ce972ce5e7fad438bc83afecb1))
; Lemma: FStar.Map.lemma_InDomConstMap
;;; Fact-ids: Name FStar.Map.lemma_InDomConstMap; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2) (HasType @x4 @x1))
     ;; def=FStar.Map.fsti(132,56-132,78); use=FStar.Map.fsti(132,56-132,78)
     (BoxBool_proj_0 (FStar.Map.contains @u0 @x1 @x2 (FStar.Map.const @u0 @x1 @x2 @x3) @x4)))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 (FStar.Map.const @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Map.lemma_InDomConstMap))
  :named lemma_FStar.Map.lemma_InDomConstMap))
; Lemma: FStar.Map.lemma_SelConst
;;; Fact-ids: Name FStar.Map.lemma_SelConst; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2) (HasType @x4 @x1))
     ;; def=FStar.Map.fsti(104,51-104,73); use=FStar.Map.fsti(104,51-104,73)
     (= (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.const @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.const @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Map.lemma_SelConst))
  :named lemma_FStar.Map.lemma_SelConst))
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
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(50,17-50,57); use=Pulse.Lib.PCM.Map.fst(50,17-50,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Map.map @u2 @x4 @x3))
      ;; def=Pulse.Lib.PCM.Map.fst(50,31-50,54); use=Pulse.Lib.PCM.Map.fst(50,31-50,54)
      (Valid
       ;; def=Pulse.Lib.PCM.Map.fst(50,31-50,54); use=Pulse.Lib.PCM.Map.fst(50,31-50,54)
       (Pulse.Lib.PCM.Map.composable_maps @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_64292ef4ce34e08d66dbf7b60ee51505))
  :named refinement_interpretation_Tm_refine_64292ef4ce34e08d66dbf7b60ee51505))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
      (Valid
       ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Map.t @u2 @x3 @x4))
      ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Map.fst(35,4-35,53)
      (Valid
       ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Map.fst(35,4-35,53)
       (FStar.Set.equal
        @x3
        (FStar.Map.domain @u2 @x3 @x4 @x1)
        (FStar.Set.complement @x3 (FStar.Set.empty @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named refinement_interpretation_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(50,17-50,57); use=Pulse.Lib.PCM.Map.fst(50,17-50,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_64292ef4ce34e08d66dbf7b60ee51505))
  :named refinement_kinding_Tm_refine_64292ef4ce34e08d66dbf7b60ee51505))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named refinement_kinding_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
      :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable.1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.composable))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose.1))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.compose))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.composable_maps@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       (Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.composable_maps@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Lib.PCM.Map.composable_maps.1))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Map.composable_maps))
  :named token_correspondence_Pulse.Lib.PCM.Map.composable_maps))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,4-47,16); use=Pulse.Lib.PCM.Map.fst(47,4-47,16)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Map.fst(47,4-47,16); use=Pulse.Lib.PCM.Map.fst(47,4-47,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.compose_maps@tok @u0) @x1) @x2) @x3)
         @x4)
        @x5)
       (Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Map.compose_maps@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Lib.PCM.Map.compose_maps.1))
    :pattern ((Pulse.Lib.PCM.Map.compose_maps@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Map.compose_maps))
  :named token_correspondence_Pulse.Lib.PCM.Map.compose_maps))
; tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c.1)))
    :pattern ((Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
    :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; tot_fun_Tm_abs_3a882e0b9a511731566eadc7c2452ca9
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(165,28-165,53); use=Pulse.Lib.PCM.Map.fst(165,28-165,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (IsTotFun (Tm_abs_3a882e0b9a511731566eadc7c2452ca9 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_3a882e0b9a511731566eadc7c2452ca9 @u0 @x1 @x2 @x3))
    :qid tot_fun_Tm_abs_3a882e0b9a511731566eadc7c2452ca9))
  :named tot_fun_Tm_abs_3a882e0b9a511731566eadc7c2452ca9))
; tot_fun_Tm_abs_b9c95d1be39a335c721f0cbddd70465a
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(167,34-167,68); use=Pulse.Lib.PCM.Map.fst(167,34-167,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u0 @x1 @x2 @x3))
     ;; def=Pulse.Lib.PCM.Map.fst(167,34-167,68); use=Pulse.Lib.PCM.Map.fst(167,34-167,68)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u0 @x1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u0 @x1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_b9c95d1be39a335c721f0cbddd70465a.1)))
    :pattern ((Tm_abs_b9c95d1be39a335c721f0cbddd70465a @u0 @x1 @x2 @x3))
    :qid tot_fun_Tm_abs_b9c95d1be39a335c721f0cbddd70465a))
  :named tot_fun_Tm_abs_b9c95d1be39a335c721f0cbddd70465a))
; tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (IsTotFun (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :pattern ((Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :qid tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; tot_fun_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(166,32-166,66); use=Pulse.Lib.PCM.Map.fst(166,32-166,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u0 @x1 @x2 @x3))
     ;; def=Pulse.Lib.PCM.Map.fst(166,32-166,66); use=Pulse.Lib.PCM.Map.fst(166,32-166,66)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u0 @x1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u0 @x1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc.1)))
    :pattern ((Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc @u0 @x1 @x2 @x3))
    :qid tot_fun_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc))
  :named tot_fun_Tm_abs_eba6cfd78cd0ff9773276dfb36f7f1dc))
; tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35.1)))
    :pattern ((Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
    :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Map.const; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(45,4-45,9); use=FStar.Map.fsti(45,4-45,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     (HasType (FStar.Map.const @u0 @x1 @x2 @x3) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.const @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.const))
  :named typing_FStar.Map.const))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
; free var typing
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Real.one @u0) FStar.Real.real)
    :pattern ((FStar.Real.one @u0))
    :qid typing_FStar.Real.one))
  :named typing_FStar.Real.one))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_and @x0 @x1) Prims.prop))
    :pattern ((Prims.l_and @x0 @x1))
    :qid typing_Prims.l_and))
  :named typing_Prims.l_and))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.a_map; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-7,9); use=Pulse.Lib.GhostFractionalTable.fst(7,4-7,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.GhostFractionalTable.a_map @u0 @x1)
      (FStar.PCM.pcm
       @u0
       (Pulse.Lib.PCM.Map.map
        @u0
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))))))
    :pattern ((Pulse.Lib.GhostFractionalTable.a_map @u0 @x1))
    :qid typing_Pulse.Lib.GhostFractionalTable.a_map))
  :named typing_Pulse.Lib.GhostFractionalTable.a_map))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.tab; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(9,4-9,7); use=Pulse.Lib.GhostFractionalTable.fst(9,4-9,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.GhostFractionalTable.tab @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostFractionalTable.tab @u0 @x1))
    :qid typing_Pulse.Lib.GhostFractionalTable.tab))
  :named typing_Pulse.Lib.GhostFractionalTable.tab))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.table; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(11,4-11,9); use=Pulse.Lib.GhostFractionalTable.fst(11,4-11,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     (HasType (Pulse.Lib.GhostFractionalTable.table @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostFractionalTable.table @x0))
    :qid typing_Pulse.Lib.GhostFractionalTable.table))
  :named typing_Pulse.Lib.GhostFractionalTable.table))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.gref))
  :named typing_Pulse.Lib.GhostPCMReference.gref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
      (FStar.PCM.symrel @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.composable))
  :named typing_Pulse.Lib.PCM.Fraction.composable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
      (HasType @x3 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Fraction.compose))
  :named typing_Pulse.Lib.PCM.Fraction.compose))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named typing_Pulse.Lib.PCM.Fraction.pcm_frac))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(39,4-39,19); use=Pulse.Lib.PCM.Map.fst(39,4-39,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (FStar.PCM.pcm @u0 @x1))
      (HasType @x4 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1))
      (HasType @x5 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)))
     (HasType (Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((Pulse.Lib.PCM.Map.composable_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.PCM.Map.composable_maps))
  :named typing_Pulse.Lib.PCM.Map.composable_maps))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(47,4-47,16); use=Pulse.Lib.PCM.Map.fst(47,4-47,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (FStar.PCM.pcm @u0 @x1))
      (HasType @x4 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1))
      (HasType @x5 (Tm_refine_64292ef4ce34e08d66dbf7b60ee51505 @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)))
    :pattern ((Pulse.Lib.PCM.Map.compose_maps @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.PCM.Map.compose_maps))
  :named typing_Pulse.Lib.PCM.Map.compose_maps))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(33,4-33,7); use=Pulse.Lib.PCM.Map.fst(33,4-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)))
     (HasType (Pulse.Lib.PCM.Map.map @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Map.map @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.Map.map))
  :named typing_Pulse.Lib.PCM.Map.map))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pcm'_map_of_pcm; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(135,4-135,19); use=Pulse.Lib.PCM.Map.fst(135,4-135,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.Map.pcm__map_of_pcm @u0 @x1 @x2 @x3)
      (FStar.PCM.pcm_ @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1))))
    :pattern ((Pulse.Lib.PCM.Map.pcm__map_of_pcm @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Map.pcm__map_of_pcm))
  :named typing_Pulse.Lib.PCM.Map.pcm__map_of_pcm))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(161,4-161,13); use=Pulse.Lib.PCM.Map.fst(161,4-161,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.Map.pointwise @u0 @x1 @x2 @x3)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1))))
    :pattern ((Pulse.Lib.PCM.Map.pointwise @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Map.pointwise))
  :named typing_Pulse.Lib.PCM.Map.pointwise))
; typing_Tm_abs_43c5177ce3096e0544b68d2137673a75
;;; Fact-ids: Name Pulse.Lib.PCM.Map.composable_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(44,4-44,54); use=Pulse.Lib.PCM.Map.fst(44,4-44,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_43c5177ce3096e0544b68d2137673a75 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_43c5177ce3096e0544b68d2137673a75 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_43c5177ce3096e0544b68d2137673a75))
  :named typing_Tm_abs_43c5177ce3096e0544b68d2137673a75))
; typing_Tm_abs_441c033ac1ba396856ad0a4e5158be34
;;; Fact-ids: Name Pulse.Lib.PCM.Map.compose_maps; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(53,23-53,55); use=Pulse.Lib.PCM.Map.fst(53,23-53,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_441c033ac1ba396856ad0a4e5158be34 @x0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2))
    :pattern ((Tm_abs_441c033ac1ba396856ad0a4e5158be34 @x0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_441c033ac1ba396856ad0a4e5158be34))
  :named typing_Tm_abs_441c033ac1ba396856ad0a4e5158be34))
; typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)
     (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1))
    :pattern ((Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1))
    :qid typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1)
     (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1))
    :pattern ((Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :qid typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
; typing_Tm_abs_c87be6537035f45b2fb24d3ce74f635c
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_c87be6537035f45b2fb24d3ce74f635c @u0 @x1 @x2 @x3)
     (Tm_arrow_78c3ff6a9dc1dc8c1af2b579937d6d94 @u0 @x1 @x2))
    :pattern ((Tm_abs_c87be6537035f45b2fb24d3ce74f635c @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_c87be6537035f45b2fb24d3ce74f635c))
  :named typing_Tm_abs_c87be6537035f45b2fb24d3ce74f635c))
; typing_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640
;;; Fact-ids: Name Pulse.Lib.PCM.Map.pointwise; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(169,26-169,58); use=Pulse.Lib.PCM.Map.fst(169,26-169,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_e79098ed2b882fe4ac5d75bc374b8640 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640))
  :named typing_Tm_abs_e79098ed2b882fe4ac5d75bc374b8640))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (max: Prims.nat).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_table’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(11,22-11,25)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(36,2-36,37)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(36,2-36,37)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.is_table, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (max: Prims.nat).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let placeless_is_table’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(11,22-11,25)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(38,34-38,59)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(38,34-38,59)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.placeless_is_table, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(11,22-11,25)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(42,2-43,21)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(42,2-43,21)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.carrier (Universe Term) Term)
(declare-fun Pulse.Lib.GhostFractionalTable.singleton (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_9627eda3579e7fb5998909fcc3eab977 (Universe Term Term Term Term) Term)
; Equation for Pulse.Lib.GhostFractionalTable.carrier
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.carrier; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(8,4-8,11); use=Pulse.Lib.GhostFractionalTable.fst(8,4-8,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.carrier @u0 @x1)
     (Pulse.Lib.PCM.Map.map
      @u0
      Prims.nat
      (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Pulse.Lib.GhostFractionalTable.carrier @u0 @x1))
    :qid equation_Pulse.Lib.GhostFractionalTable.carrier))
  :named equation_Pulse.Lib.GhostFractionalTable.carrier))
; Equation for Pulse.Lib.GhostFractionalTable.singleton
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.singleton; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(26,4-26,13); use=Pulse.Lib.GhostFractionalTable.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.singleton @u0 @x1 @x2 @x3 @x4)
     (FStar.Map.map_literal
      @u0
      Prims.nat
      (FStar.Pervasives.Native.option
       @u0
       (FStar.Pervasives.Native.tuple2
        @u0
        U_zero
        (FStar.Pervasives.Native.option @u0 @x1)
        PulseCore.FractionalPermission.perm))
      (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u0 @x1 @x4 @x3 @x2)))
    :pattern ((Pulse.Lib.GhostFractionalTable.singleton @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.GhostFractionalTable.singleton))
  :named equation_Pulse.Lib.GhostFractionalTable.singleton))
; interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.singleton; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13); use=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u1 @x2 @x3 @x4 @x5) @x0)
     (let ((@lb6 (Prims.op_Equality Prims.nat @x0 @x5)))
      (ite
       (= @lb6 (BoxBool true))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm
         @x3
         @x4))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)))))
    :pattern ((ApplyTT (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
  :named interpretation_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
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
; Lemma: Pulse.Lib.GhostPCMReference.pts_to_is_timeless
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to_is_timeless; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31)
     (Valid
      ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31)
      (Pulse.Lib.Core.timeless (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.GhostPCMReference.pts_to_is_timeless))
  :named lemma_Pulse.Lib.GhostPCMReference.pts_to_is_timeless))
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
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.carrier; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(8,4-8,11); use=Pulse.Lib.GhostFractionalTable.fst(8,4-8,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.GhostFractionalTable.carrier @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.GhostFractionalTable.carrier @u0 @x1))
    :qid typing_Pulse.Lib.GhostFractionalTable.carrier))
  :named typing_Pulse.Lib.GhostFractionalTable.carrier))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.singleton; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(26,4-26,13); use=Pulse.Lib.GhostFractionalTable.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostFractionalTable.singleton @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.GhostFractionalTable.carrier @u0 @x1)))
    :pattern ((Pulse.Lib.GhostFractionalTable.singleton @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostFractionalTable.singleton))
  :named typing_Pulse.Lib.GhostFractionalTable.singleton))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(44,4-44,10); use=Pulse.Lib.GhostPCMReference.fsti(44,4-44,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostPCMReference.pts_to))
  :named typing_Pulse.Lib.GhostPCMReference.pts_to))
; typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.singleton; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13); use=Pulse.Lib.GhostFractionalTable.fst(30,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1))
    :pattern ((Tm_abs_9627eda3579e7fb5998909fcc3eab977 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
  :named typing_Tm_abs_9627eda3579e7fb5998909fcc3eab977))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a).
;   (* - Could not prove post-condition *)
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       (forall (any_result: Type0).
;           Pulse.Lib.PCM.Map.map Prims.nat
;             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a)) ==
;           any_result ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.Lib.GhostPCMReference.pts_to t
;                 (Pulse.Lib.GhostFractionalTable.singleton i f (FStar.Pervasives.Native.Some p)) ==
;               any_result ==>
;               Prims.hasEq Prims.nat)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let placeless_pts_to’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(11,22-11,25)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_type U_zero))
           ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
           (= Prims.nat @x5))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_type U_zero))
              ;; def=Pulse.Lib.GhostPCMReference.fsti(45,6-45,7); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
              (=
               (Pulse.Lib.PCM.Map.map
                U_zero
                Prims.nat
                (Pulse.Lib.PCM.Fraction.fractional
                 U_zero
                 (FStar.Pervasives.Native.option U_zero @x0)))
               @x6))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Send.fsti(147,29-147,30); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
                 (=
                  (Pulse.Lib.GhostPCMReference.pts_to
                   U_zero
                   (Pulse.Lib.PCM.Map.map
                    U_zero
                    Prims.nat
                    (Pulse.Lib.PCM.Fraction.fractional
                     U_zero
                     (FStar.Pervasives.Native.option U_zero @x0)))
                   (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
                   (FStar.Ghost.reveal U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0) @x1)
                   (Pulse.Lib.GhostFractionalTable.singleton
                    U_zero
                    @x0
                    @x2
                    @x3
                    (FStar.Pervasives.Native.Some U_zero @x0 @x4)))
                  @x7))
                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(11,22-11,25)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(45,35-45,60)
                  (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.placeless_pts_to, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.GhostFractionalTable.full_table_above (Universe Term Term) Term)
(declare-fun Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d (Universe Term Term) Term)
; Equation for Pulse.Lib.GhostFractionalTable.full_table_above
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(18,4-18,20); use=Pulse.Lib.GhostFractionalTable.fst(18,4-18,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostFractionalTable.full_table_above @u0 @x1 @x2)
     (FStar.Map.map_literal
      @u0
      Prims.nat
      (FStar.Pervasives.Native.option
       @u0
       (FStar.Pervasives.Native.tuple2
        @u0
        U_zero
        (FStar.Pervasives.Native.option @u0 @x1)
        PulseCore.FractionalPermission.perm))
      (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostFractionalTable.full_table_above @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostFractionalTable.full_table_above))
  :named equation_Pulse.Lib.GhostFractionalTable.full_table_above))
; interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31); use=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u1 @x2 @x3) @x0)
     (let ((@lb4 (Prims.op_LessThan @x0 @x3)))
      (ite
       (= @lb4 (BoxBool true))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         (FStar.Pervasives.Native.option @u1 @x2)
         PulseCore.FractionalPermission.perm
         (FStar.Pervasives.Native.None @u1 @x2)
         (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value))))))
    :pattern ((ApplyTT (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
  :named interpretation_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(18,4-18,20); use=Pulse.Lib.GhostFractionalTable.fst(18,4-18,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat))
     (HasType
      (Pulse.Lib.GhostFractionalTable.full_table_above @u0 @x1 @x2)
      (Pulse.Lib.GhostFractionalTable.carrier @u0 @x1)))
    :pattern ((Pulse.Lib.GhostFractionalTable.full_table_above @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostFractionalTable.full_table_above))
  :named typing_Pulse.Lib.GhostFractionalTable.full_table_above))
; typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d
;;; Fact-ids: Name Pulse.Lib.GhostFractionalTable.full_table_above; Namespace Pulse.Lib.GhostFractionalTable
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31); use=Pulse.Lib.GhostFractionalTable.fst(22,4-24,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u0 @x1 @x2)
     (Tm_arrow_b69413eacbbcd92b68acfb5f8084e3f8 @u0 @x1))
    :pattern ((Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d @u0 @x1 @x2))
    :qid typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
  :named typing_Tm_abs_99ce11f7360e2c86f7b8fea5d8b4ba4d))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_f4cce42159f052bd4bd4cd71869e82e1))
  :named @kick_partial_app_f4cce42159f052bd4bd4cd71869e82e1))
; Encoding query formula : forall (a: Type0).
;   Prims.hasEq Prims.nat /\
;   (Pulse.Lib.GhostFractionalTable.a_map a).refine (Pulse.Lib.GhostFractionalTable.full_table_above 0
;     )
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(52,13-52,22): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(52,13-52,57): st
; @Pulse.Lib.GhostFractionalTable.fst(52,13-52,57): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(51,1-54,6): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(51,1-54,6): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(51,1-54,6): check_tot_bind
; @Pulse.Lib.GhostFractionalTable.fst(51,1-54,6): Tm_TotBind
; @Pulse.Lib.GhostFractionalTable.fst(51,1-54,6): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.create] (...)’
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
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostFractionalTable.fst(52,17-52,22)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostFractionalTable.fst(52,17-52,22)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostFractionalTable.fst(52,17-52,22)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostFractionalTable.fst(52,17-52,22)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm__item__refine@tok U_zero)
            (Pulse.Lib.PCM.Map.map
             U_zero
             Prims.nat
             (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.full_table_above U_zero @x0 (BoxInt 0)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.create, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.equal (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.upd (Universe Term Term Term Term Term) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_preserving_upd (Universe Term Term Term Term) Term)
(declare-fun FStar.Set.singleton (Term Term) Term)
(declare-fun FStar.Set.union (Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd (Universe Term Term Term) Term)
(declare-fun
 Pulse.Lib.PCM.Map.lift_frame_preserving_upd
 (Universe Term Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_47d34a25fe2e6eacda604155ac161bdb (Universe Term Term Term) Term)
(declare-fun
 Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; _:       v:       fractional a         { pcm_frac.refine v /\           FStar.PCM.compatible pcm_frac (FStar.Pervasives.Native.Some (v0, 1.0R)) v }   -> v_new:     fractional a       { pcm_frac.refine v_new /\         FStar.PCM.compatible pcm_frac (FStar.Pervasives.Native.Some (v1, 1.0R)) v_new /\         (forall (frame:             fractional a               {FStar.PCM.composable pcm_frac (FStar.Pervasives.Native.Some (v0, 1.0R)) frame}).             {:pattern FStar.PCM.composable pcm_frac (FStar.Pervasives.Native.Some (v0, 1.0R)) frame}             FStar.PCM.composable pcm_frac (FStar.Pervasives.Native.Some (v1, 1.0R)) frame /\             (FStar.PCM.op pcm_frac (FStar.Pervasives.Native.Some (v0, 1.0R)) frame == _ ==>               FStar.PCM.op pcm_frac (FStar.Pervasives.Native.Some (v1, 1.0R)) frame == v_new)) }
(declare-fun Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e (Universe Term Term Term) Term)
; full_m0: v: map k a {(pointwise k p).refine v /\ FStar.PCM.compatible (pointwise k p) m0 v}   -> v_new:     map k a       { (pointwise k p).refine v_new /\         FStar.PCM.compatible (pointwise k p) (FStar.Map.upd m0 key v1) v_new /\         (forall (frame: map k a {FStar.PCM.composable (pointwise k p) m0 frame}).             {:pattern FStar.PCM.composable (pointwise k p) m0 frame}             FStar.PCM.composable (pointwise k p) (FStar.Map.upd m0 key v1) frame /\             (FStar.PCM.op (pointwise k p) m0 frame == full_m0 ==>               FStar.PCM.op (pointwise k p) (FStar.Map.upd m0 key v1) frame == v_new)) }
(declare-fun Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead (Universe Term Term Term Term Term Term) Term)
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
(declare-fun
 Tm_refine_1352e935fcdefed72d7317934cc0ab39
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_229c5fff0681969c3c4f5983edc10aa7 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_414c4eff00bac07a43543353c67755d9 (Universe Term Term) Term)
(declare-fun Tm_refine_7e2574977780c7b9296eca0585f9d2ce (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
(declare-fun Tm_refine_a0d540a3c0041f42778badb60a96d8be (Universe Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_f84df99d0d16e8a829e76283f6a72898 (Universe Term Term Term Term) Term)
; interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u1 @x2 @x3 @x5 @x4 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
; interpretation_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u1 @x2 @x4 @x3 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e))
; interpretation_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x8)
          (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid Pulse.Lib.PCM.Map_interpretation_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead))
  :named Pulse.Lib.PCM.Map_interpretation_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.frame_preserving_upd
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.frame_preserving_upd))
  :named equation_FStar.PCM.frame_preserving_upd))
; Equation for Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(50,4-50,27); use=Pulse.Lib.PCM.Fraction.fst(50,4-50,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd @u0 @x1 @x2 @x3)
     (Tm_abs_47d34a25fe2e6eacda604155ac161bdb @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd))
  :named equation_Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd))
; Equation for Pulse.Lib.PCM.Map.lift_frame_preserving_upd
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(282,4-282,29); use=Pulse.Lib.PCM.Map.fst(282,4-282,29)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (Pulse.Lib.PCM.Map.lift_frame_preserving_upd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a @u0 @x2 @x1 @x3 @x7 @x8 @x5 @x6))
    :pattern ((Pulse.Lib.PCM.Map.lift_frame_preserving_upd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid equation_Pulse.Lib.PCM.Map.lift_frame_preserving_upd))
  :named equation_Pulse.Lib.PCM.Map.lift_frame_preserving_upd))
; haseq for Tm_refine_1352e935fcdefed72d7317934cc0ab39
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Map.map @u0 @x1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_1352e935fcdefed72d7317934cc0ab39))
  :named haseqTm_refine_1352e935fcdefed72d7317934cc0ab39))
; haseq for Tm_refine_229c5fff0681969c3c4f5983edc10aa7
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_229c5fff0681969c3c4f5983edc10aa7))
  :named haseqTm_refine_229c5fff0681969c3c4f5983edc10aa7))
; haseq for Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(286,30-286,75); use=Pulse.Lib.PCM.Map.fst(286,30-286,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero @x1)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
  :named haseqTm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
; haseq for Tm_refine_414c4eff00bac07a43543353c67755d9
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2))))
    :qid haseqTm_refine_414c4eff00bac07a43543353c67755d9))
  :named haseqTm_refine_414c4eff00bac07a43543353c67755d9))
; haseq for Tm_refine_7e2574977780c7b9296eca0585f9d2ce
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Map.map @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7e2574977780c7b9296eca0585f9d2ce))
  :named haseqTm_refine_7e2574977780c7b9296eca0585f9d2ce))
; haseq for Tm_refine_8157fde0532d9ef693c74298825c2165
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8157fde0532d9ef693c74298825c2165))
  :named haseqTm_refine_8157fde0532d9ef693c74298825c2165))
; haseq for Tm_refine_a0d540a3c0041f42778badb60a96d8be
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2))))
    :qid haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named haseqTm_refine_a0d540a3c0041f42778badb60a96d8be))
; haseq for Tm_refine_bda0467d3cd9f0c6146626736bff2d1a
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; haseq for Tm_refine_f84df99d0d16e8a829e76283f6a72898
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Map.map @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_f84df99d0d16e8a829e76283f6a72898))
  :named haseqTm_refine_f84df99d0d16e8a829e76283f6a72898))
; interpretation_Tm_abs_47d34a25fe2e6eacda604155ac161bdb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(55,11-55,26); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_47d34a25fe2e6eacda604155ac161bdb @u1 @x2 @x3 @x4) @x0)
     (FStar.Pervasives.Native.Some
      @u1
      (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm)
      (FStar.Pervasives.Native.Mktuple2
       @u1
       U_zero
       @x2
       PulseCore.FractionalPermission.perm
       @x4
       (BoxReal 1.0))))
    :pattern ((ApplyTT (Tm_abs_47d34a25fe2e6eacda604155ac161bdb @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_47d34a25fe2e6eacda604155ac161bdb))
  :named interpretation_Tm_abs_47d34a25fe2e6eacda604155ac161bdb))
; interpretation_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(296,24-296,51); use=Pulse.Lib.PCM.Map.fst(296,24-296,51)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0)
     (FStar.Map.upd @u1 @x2 @x3 @x0 @x6 (ApplyTT @x8 (FStar.Map.sel @u1 @x2 @x3 @x0 @x6))))
    :pattern
     ((ApplyTT (Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a))
  :named interpretation_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; kinding_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e))
  :named kinding_Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e))
; kinding_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType (Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead @u0 @x1 @x2 @x3 @x4 @x5 @x6) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead @u0 @x1 @x2 @x3 @x4 @x5 @x6) (Tm_type @u0)))
    :qid kinding_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead))
  :named kinding_Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead))
; kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
; Lemma: FStar.Map.lemma_InDomUpd1
;;; Fact-ids: Name FStar.Map.lemma_InDomUpd1; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 @x2))
     ;; def=FStar.Map.fsti(124,52-124,106); use=FStar.Map.fsti(124,52-124,106)
     (=
      (FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x6) @x5)
      (Prims.op_BarBar (Prims.op_Equality @x1 @x4 @x5) (FStar.Map.contains @u0 @x1 @x2 @x3 @x5))))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x6) @x5))
    :qid lemma_FStar.Map.lemma_InDomUpd1))
  :named lemma_FStar.Map.lemma_InDomUpd1))
; Lemma: FStar.Map.lemma_InDomUpd2
;;; Fact-ids: Name FStar.Map.lemma_InDomUpd2; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 @x2)
      ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fsti(128,53-128,60)
      (not
       ;; def=FStar.Map.fsti(128,53-128,60); use=FStar.Map.fsti(128,53-128,60)
       (= @x5 @x4)))
     ;; def=FStar.Map.fsti(128,65-128,106); use=FStar.Map.fsti(128,65-128,106)
     (=
      (FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4)
      (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4))
    :qid lemma_FStar.Map.lemma_InDomUpd2))
  :named lemma_FStar.Map.lemma_InDomUpd2))
; Lemma: FStar.Map.lemma_SelUpd1
;;; Fact-ids: Name FStar.Map.lemma_SelUpd1; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x2))
     ;; def=FStar.Map.fsti(96,50-96,74); use=FStar.Map.fsti(96,50-96,74)
     (= (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4) @x5))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) @x4))
    :qid lemma_FStar.Map.lemma_SelUpd1))
  :named lemma_FStar.Map.lemma_SelUpd1))
; Lemma: FStar.Map.lemma_SelUpd2
;;; Fact-ids: Name FStar.Map.lemma_SelUpd2; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 @x2)
      ;; def=FStar.Map.fsti(100,51-100,58); use=FStar.Map.fsti(100,51-100,58)
      (not
       ;; def=FStar.Map.fsti(100,51-100,58); use=FStar.Map.fsti(100,51-100,58)
       (= @x5 @x4)))
     ;; def=FStar.Map.fsti(100,63-100,94); use=FStar.Map.fsti(100,63-100,94)
     (=
      (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4)
      (FStar.Map.sel @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x5 @x6) @x4))
    :qid lemma_FStar.Map.lemma_SelUpd2))
  :named lemma_FStar.Map.lemma_SelUpd2))
; Lemma: FStar.Map.lemma_UpdDomain
;;; Fact-ids: Name FStar.Map.lemma_UpdDomain; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x2))
     ;; def=FStar.Map.fsti(153,17-153,84); use=FStar.Map.fsti(153,17-153,84)
     (Valid
      ;; def=FStar.Map.fsti(153,17-153,84); use=FStar.Map.fsti(153,17-153,84)
      (FStar.Set.equal
       @x1
       (FStar.Map.domain @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5))
       (FStar.Set.union @x1 (FStar.Map.domain @u0 @x1 @x2 @x3) (FStar.Set.singleton @x1 @x4)))))
    :pattern ((FStar.Map.domain @u0 @x1 @x2 (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_FStar.Map.lemma_UpdDomain))
  :named lemma_FStar.Map.lemma_UpdDomain))
; Lemma: FStar.Map.lemma_equal_elim
;;; Fact-ids: Name FStar.Map.lemma_equal_elim; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     ;; def=FStar.Map.fsti(183,37-183,64); use=FStar.Map.fsti(183,37-183,64)
     (iff
      ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fsti(183,38-183,49)
      (Valid
       ;; def=FStar.Map.fsti(183,38-183,49); use=FStar.Map.fsti(183,38-183,49)
       (FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
      ;; def=FStar.Map.fsti(183,55-183,63); use=FStar.Map.fsti(183,55-183,63)
      (= @x3 @x4)))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Map.lemma_equal_elim))
  :named lemma_FStar.Map.lemma_equal_elim))
; Lemma: FStar.Map.lemma_equal_intro
;;; Fact-ids: Name FStar.Map.lemma_equal_intro; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2))
      ;; def=FStar.Map.fsti(173,39-174,75); use=FStar.Map.fsti(173,39-174,75)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         ;; def=FStar.Map.fsti(173,50-174,74); use=FStar.Map.fsti(173,50-174,74)
         (and
          ;; def=FStar.Map.fsti(173,50-173,70); use=FStar.Map.fsti(173,50-173,70)
          (= (FStar.Map.sel @u0 @x1 @x2 @x3 @x5) (FStar.Map.sel @u0 @x1 @x2 @x4 @x5))
          ;; def=FStar.Map.fsti(174,45-174,74); use=FStar.Map.fsti(174,45-174,74)
          (= (FStar.Map.contains @u0 @x1 @x2 @x3 @x5) (FStar.Map.contains @u0 @x1 @x2 @x4 @x5))))
        :qid lemma_FStar.Map.lemma_equal_intro.1)))
     ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fsti(175,38-175,51)
     (Valid
      ;; def=FStar.Map.fsti(175,38-175,51); use=FStar.Map.fsti(175,38-175,51)
      (FStar.Map.equal @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Map.lemma_equal_intro))
  :named lemma_FStar.Map.lemma_equal_intro))
; Lemma: FStar.Set.mem_singleton
;;; Fact-ids: Name FStar.Set.mem_singleton; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     ;; def=FStar.Set.fsti(66,12-66,41); use=FStar.Set.fsti(66,12-66,41)
     (= (FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)) (Prims.op_Equality @x0 @x1 @x2)))
    :pattern ((FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)))
    :qid lemma_FStar.Set.mem_singleton))
  :named lemma_FStar.Set.mem_singleton))
; Lemma: FStar.Set.mem_union
;;; Fact-ids: Name FStar.Set.mem_union; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(71,12-71,58); use=FStar.Set.fsti(71,12-71,58)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3))
      (Prims.op_BarBar (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_union))
  :named lemma_FStar.Set.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Map.map @u2 @x3 @x4))
         (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5))
        @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
        (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
        (FStar.Map.upd
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
         @x7
         (FStar.Ghost.reveal @u2 @x4 @x8))
        @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(161,4-163,53)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u2 @x3 @x4 @x5 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable
            @u2
            (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
            (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
            (FStar.Map.upd
             @u2
             @x3
             @x4
             (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
             @x7
             (FStar.Ghost.reveal @u2 @x4 @x8))
            @x10))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (=
            (FStar.PCM.op
             @u2
             (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
             (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
             (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
             @x10)
            @x9)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (=
            (FStar.PCM.op
             @u2
             (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
             (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
             (FStar.Map.upd
              @u2
              @x3
              @x4
              (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
              @x7
              (FStar.Ghost.reveal @u2 @x4 @x8))
             @x10)
            @x1))))
        :pattern
         ((FStar.PCM.composable
           @u2
           (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
           (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
           (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
           @x10))
        :qid refinement_interpretation_Tm_refine_1352e935fcdefed72d7317934cc0ab39.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_1352e935fcdefed72d7317934cc0ab39))
  :named refinement_interpretation_Tm_refine_1352e935fcdefed72d7317934cc0ab39))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          @x4
          (BoxReal 1.0)))
        @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(161,4-163,53)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x5))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable
            @u2
            (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
            (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
            (FStar.Pervasives.Native.Some
             @u2
             (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
             (FStar.Pervasives.Native.Mktuple2
              @u2
              U_zero
              @x3
              PulseCore.FractionalPermission.perm
              @x4
              (BoxReal 1.0)))
            @x7))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (=
            (FStar.PCM.op
             @u2
             (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
             (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
             (FStar.Pervasives.Native.Some
              @u2
              (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               @u2
               U_zero
               @x3
               PulseCore.FractionalPermission.perm
               (FStar.Ghost.reveal @u2 @x3 @x5)
               (BoxReal 1.0)))
             @x7)
            @x6)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (=
            (FStar.PCM.op
             @u2
             (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
             (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
             (FStar.Pervasives.Native.Some
              @u2
              (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               @u2
               U_zero
               @x3
               PulseCore.FractionalPermission.perm
               @x4
               (BoxReal 1.0)))
             @x7)
            @x1))))
        :pattern
         ((FStar.PCM.composable
           @u2
           (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
           (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
           (FStar.Pervasives.Native.Some
            @u2
            (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
            (FStar.Pervasives.Native.Mktuple2
             @u2
             U_zero
             @x3
             PulseCore.FractionalPermission.perm
             (FStar.Ghost.reveal @u2 @x3 @x5)
             (BoxReal 1.0)))
           @x7))
        :qid refinement_interpretation_Tm_refine_229c5fff0681969c3c4f5983edc10aa7.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_229c5fff0681969c3c4f5983edc10aa7))
  :named refinement_interpretation_Tm_refine_229c5fff0681969c3c4f5983edc10aa7))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(286,30-286,75); use=Pulse.Lib.PCM.Map.fst(286,30-286,75)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.PCM.Map.fst(286,39-286,72); use=Pulse.Lib.PCM.Map.fst(286,39-286,72)
      (=
       (FStar.Map.sel
        @u2
        @x3
        @x4
        (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x5)
        @x1)
       (FStar.Ghost.reveal @u2 @x4 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
  :named refinement_interpretation_Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_414c4eff00bac07a43543353c67755d9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_interpretation_Tm_refine_414c4eff00bac07a43543353c67755d9))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
        (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
        (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7e2574977780c7b9296eca0585f9d2ce))
  :named refinement_interpretation_Tm_refine_7e2574977780c7b9296eca0585f9d2ce))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          (BoxReal 1.0)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_interpretation_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(161,4-163,53)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable @u2 @x3 @x4 @x5 @x8))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (= (FStar.PCM.op @u2 @x3 @x4 @x6 @x8) @x7)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (= (FStar.PCM.op @u2 @x3 @x4 @x5 @x8) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x3 @x4 @x6 @x8))
        :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Map.map @u2 @x3 @x4))
         (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Map.map @u2 @x3 @x4)
        (Pulse.Lib.PCM.Map.pointwise @u2 @x4 @x3 @x5)
        (FStar.Ghost.reveal @u2 (Pulse.Lib.PCM.Map.map @u2 @x3 @x4) @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_f84df99d0d16e8a829e76283f6a72898))
  :named refinement_interpretation_Tm_refine_f84df99d0d16e8a829e76283f6a72898))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_1352e935fcdefed72d7317934cc0ab39 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1352e935fcdefed72d7317934cc0ab39))
  :named refinement_kinding_Tm_refine_1352e935fcdefed72d7317934cc0ab39))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_229c5fff0681969c3c4f5983edc10aa7 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_229c5fff0681969c3c4f5983edc10aa7))
  :named refinement_kinding_Tm_refine_229c5fff0681969c3c4f5983edc10aa7))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(286,30-286,75); use=Pulse.Lib.PCM.Map.fst(286,30-286,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
  :named refinement_kinding_Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_414c4eff00bac07a43543353c67755d9 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
  :named refinement_kinding_Tm_refine_414c4eff00bac07a43543353c67755d9))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_7e2574977780c7b9296eca0585f9d2ce @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7e2574977780c7b9296eca0585f9d2ce))
  :named refinement_kinding_Tm_refine_7e2574977780c7b9296eca0585f9d2ce))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a0d540a3c0041f42778badb60a96d8be @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
  :named refinement_kinding_Tm_refine_a0d540a3c0041f42778badb60a96d8be))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_f84df99d0d16e8a829e76283f6a72898 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f84df99d0d16e8a829e76283f6a72898))
  :named refinement_kinding_Tm_refine_f84df99d0d16e8a829e76283f6a72898))
; free var typing
;;; Fact-ids: Name FStar.Map.equal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(167,4-167,9); use=FStar.Map.fsti(167,4-167,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.equal @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Map.equal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.equal))
  :named typing_FStar.Map.equal))
; free var typing
;;; Fact-ids: Name FStar.Map.upd; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(42,4-42,7); use=FStar.Map.fsti(42,4-42,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 @x2))
     (HasType (FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.upd @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Map.upd))
  :named typing_FStar.Map.upd))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.frame_preserving_upd))
  :named typing_FStar.PCM.frame_preserving_upd))
; free var typing
;;; Fact-ids: Name FStar.Set.singleton; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(36,4-36,13); use=FStar.Set.fsti(36,4-36,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (HasType (FStar.Set.singleton @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.singleton @x0 @x1))
    :qid typing_FStar.Set.singleton))
  :named typing_FStar.Set.singleton))
; free var typing
;;; Fact-ids: Name FStar.Set.union; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(39,4-39,9); use=FStar.Set.fsti(39,4-39,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.union @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.union @x0 @x1 @x2))
    :qid typing_FStar.Set.union))
  :named typing_FStar.Set.union))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(50,4-50,27); use=Pulse.Lib.PCM.Fraction.fst(50,4-50,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)) (HasType @x3 @x1))
     (HasType
      (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd @u0 @x1 @x2 @x3)
      (FStar.PCM.frame_preserving_upd
       @u0
       (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
       (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
       (FStar.Pervasives.Native.Some
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u0
         U_zero
         @x1
         PulseCore.FractionalPermission.perm
         (FStar.Ghost.reveal @u0 @x1 @x2)
         (BoxReal 1.0)))
       (FStar.Pervasives.Native.Some
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u0
         U_zero
         @x1
         PulseCore.FractionalPermission.perm
         @x3
         (BoxReal 1.0))))))
    :pattern ((Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd))
  :named typing_Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(282,4-282,29); use=Pulse.Lib.PCM.Map.fst(282,4-282,29)
  (forall
    ((@u0 Universe)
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
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (FStar.PCM.pcm @u0 @x1))
      (HasType @x4 (FStar.Ghost.erased @u0 @x1))
      (HasType @x5 (FStar.Ghost.erased @u0 @x1))
      (HasType
       @x6
       (FStar.PCM.frame_preserving_upd
        @u0
        @x1
        @x3
        (FStar.Ghost.reveal @u0 @x1 @x4)
        (FStar.Ghost.reveal @u0 @x1 @x5)))
      (HasType @x7 (FStar.Ghost.erased @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)))
      (HasType @x8 (Tm_refine_35a8ee89ac2213cd1a6b14a3ff3ff246 @u0 @x2 @x1 @x7 @x4)))
     (HasType
      (Pulse.Lib.PCM.Map.lift_frame_preserving_upd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.frame_preserving_upd
       @u0
       (Pulse.Lib.PCM.Map.map @u0 @x2 @x1)
       (Pulse.Lib.PCM.Map.pointwise @u0 @x1 @x2 @x3)
       (FStar.Ghost.reveal @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1) @x7)
       (FStar.Map.upd
        @u0
        @x2
        @x1
        (FStar.Ghost.reveal @u0 (Pulse.Lib.PCM.Map.map @u0 @x2 @x1) @x7)
        @x8
        (FStar.Ghost.reveal @u0 @x1 @x5)))))
    :pattern ((Pulse.Lib.PCM.Map.lift_frame_preserving_upd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Lib.PCM.Map.lift_frame_preserving_upd))
  :named typing_Pulse.Lib.PCM.Map.lift_frame_preserving_upd))
; typing_Tm_abs_47d34a25fe2e6eacda604155ac161bdb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(55,11-55,26); use=Pulse.Lib.PCM.Fraction.fst(55,11-55,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_47d34a25fe2e6eacda604155ac161bdb @u0 @x1 @x2 @x3)
     (Tm_arrow_1132d12a125452a2ac60ab39e01ebe8e @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_47d34a25fe2e6eacda604155ac161bdb @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_47d34a25fe2e6eacda604155ac161bdb))
  :named typing_Tm_abs_47d34a25fe2e6eacda604155ac161bdb))
; typing_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a
;;; Fact-ids: Name Pulse.Lib.PCM.Map.lift_frame_preserving_upd; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(296,24-296,51); use=Pulse.Lib.PCM.Map.fst(296,24-296,51)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_ae5aabfee1b1f1f188c082d33e3f1ead @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a))
  :named typing_Tm_abs_5a9e4e5a4abd7505b262b3595c392f3a))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
(push) ;; push{1
; universe local constant
(declare-fun uu___438 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0b8ad1ad6b54b3a97a5148aeed433e84))
  :named @kick_partial_app_0b8ad1ad6b54b3a97a5148aeed433e84))


(declare-fun Tm_refine_84958873bf87c4a0028e75348b437d63 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_84958873bf87c4a0028e75348b437d63 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_84958873bf87c4a0028e75348b437d63 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_84958873bf87c4a0028e75348b437d63))
  :named refinement_kinding_Tm_refine_84958873bf87c4a0028e75348b437d63))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84958873bf87c4a0028e75348b437d63 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.PCM.Map.map
        @u2
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))))
      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Map.map
           @u2
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))))
         (Pulse.Lib.PCM.Map.pointwise
          @u2
          (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))
          Prims.nat
          (Pulse.Lib.PCM.Fraction.pcm_frac @u2 (FStar.Pervasives.Native.option @u2 @x3))))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Map.map
         @u2
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3)))
        (Pulse.Lib.PCM.Map.pointwise
         @u2
         (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))
         Prims.nat
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 (FStar.Pervasives.Native.option @u2 @x3)))
        (Pulse.Lib.GhostFractionalTable.singleton
         @u2
         @x3
         @x4
         (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84958873bf87c4a0028e75348b437d63 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_84958873bf87c4a0028e75348b437d63))
  :named refinement_interpretation_Tm_refine_84958873bf87c4a0028e75348b437d63))
; haseq for Tm_refine_84958873bf87c4a0028e75348b437d63
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_84958873bf87c4a0028e75348b437d63 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       @u0
       (Pulse.Lib.PCM.Map.map
        @u0
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_84958873bf87c4a0028e75348b437d63 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_84958873bf87c4a0028e75348b437d63))
  :named haseqTm_refine_84958873bf87c4a0028e75348b437d63))

(declare-fun Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16))
  :named refinement_kinding_Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.PCM.Map.map
        @u2
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))))
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Map.map
         @u2
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3)))
        (Pulse.Lib.GhostFractionalTable.a_map @u2 @x3)
        (Pulse.Lib.GhostFractionalTable.singleton
         @u2
         @x3
         @x4
         (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16))
  :named refinement_interpretation_Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16))
; haseq for Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       @u0
       (Pulse.Lib.PCM.Map.map
        @u0
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6eef840a10c3ce87e5983a4b00ef1e16))
  :named haseqTm_refine_6eef840a10c3ce87e5983a4b00ef1e16))

(declare-fun Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
  :named refinement_kinding_Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.PCM.Map.map
        @u2
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))))
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.Map.map
         @u2
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3)))
        (Pulse.Lib.PCM.Map.pointwise
         @u2
         (Pulse.Lib.PCM.Fraction.fractional @u2 (FStar.Pervasives.Native.option @u2 @x3))
         Prims.nat
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 (FStar.Pervasives.Native.option @u2 @x3)))
        (Pulse.Lib.GhostFractionalTable.singleton
         @u2
         @x3
         @x4
         (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
  :named refinement_interpretation_Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
; haseq for Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       @u0
       (Pulse.Lib.PCM.Map.map
        @u0
        Prims.nat
        (Pulse.Lib.PCM.Fraction.fractional @u0 (FStar.Pervasives.Native.option @u0 @x1))))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
  :named haseqTm_refine_d51814ae2528848a2c22a6e5c49d1fb9))
; Encoding query formula : forall (a: Type)
;   (i: Prims.nat)
;   (r0: FStar.Pervasives.Native.option a)
;   (r1: FStar.Pervasives.Native.option a).
;   Prims.hasEq Prims.nat /\
;   (forall (b:
;       FStar.PCM.frame_preserving_upd Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (r0, 1.0R))
;         (FStar.Pervasives.Native.Some (r1, 1.0R))).
;       Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd r0 r1 == b ==>
;       Prims.hasEq Prims.nat /\
;       (forall (any_result: Type0).
;           Prims.nat == any_result ==>
;           (forall (any_result: Type).
;               Pulse.Lib.PCM.Map.map Prims.nat
;                 (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a)) ==
;               any_result ==>
;               Prims.hasEq Prims.nat /\
;               (forall (any_result: Type0).
;                   Prims.nat == any_result ==>
;                   (forall (any_result:
;                       FStar.PCM.pcm (Pulse.Lib.PCM.Map.map Prims.nat
;                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a))))
;                     .
;                       Pulse.Lib.PCM.Map.pointwise Prims.nat Pulse.Lib.PCM.Fraction.pcm_frac ==
;                       any_result ==>
;                       Prims.hasEq Prims.nat /\
;                       (forall (any_result: Type0).
;                           Prims.nat == any_result ==>
;                           (forall (any_result: Type).
;                               Pulse.Lib.PCM.Map.map Prims.nat
;                                 (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a
;                                     )) ==
;                               any_result ==>
;                               Prims.hasEq Prims.nat /\
;                               (forall (any_result: Type0).
;                                   Prims.nat == any_result ==>
;                                   (forall (any_result: Type).
;                                       Pulse.Lib.PCM.Map.map Prims.nat
;                                         (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                 a)) ==
;                                       any_result ==>
;                                       (forall (any_result:
;                                           FStar.Ghost.erased (Pulse.Lib.PCM.Map.map Prims.nat
;                                                 (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                         a)))).
;                                           Pulse.Lib.GhostFractionalTable.singleton i
;                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                             r0 ==
;                                           any_result ==>
;                                           (forall (any_result:
;                                               Pulse.Lib.PCM.Map.map Prims.nat
;                                                 (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                         a))).
;                                               Pulse.Lib.GhostFractionalTable.singleton i
;                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                 r0 ==
;                                               any_result ==>
;                                               Prims.hasEq Prims.nat /\
;                                               (forall (any_result: Type0).
;                                                   Prims.nat == any_result ==>
;                                                   Prims.hasEq Prims.nat /\
;                                                   (forall (any_result: Type0).
;                                                       Prims.nat == any_result ==>
;                                                       (forall (any_result: Type).
;                                                           Pulse.Lib.PCM.Map.map Prims.nat
;                                                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                     a)) ==
;                                                           any_result ==>
;                                                           Prims.hasEq Prims.nat /\
;                                                           (forall (any_result: Type0).
;                                                               Prims.nat == any_result ==>
;                                                               (forall (any_result: Type).
;                                                                   Pulse.Lib.PCM.Map.map Prims.nat
;                                                                     (Pulse.Lib.PCM.Fraction.fractional
;                                                                         (FStar.Pervasives.Native.option
;                                                                             a)) ==
;                                                                   any_result ==>
;                                                                   (forall (any_result:
;                                                                       FStar.Ghost.erased (Pulse.Lib.PCM.Map.map
;                                                                             Prims.nat
;                                                                             (Pulse.Lib.PCM.Fraction.fractional
;                                                                                 (FStar.Pervasives.Native.option
;                                                                                     a)))).
;                                                                       Pulse.Lib.GhostFractionalTable.singleton
;                                                                         i
;                                                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                                                         r0 ==
;                                                                       any_result ==>
;                                                                       (forall (any_result:
;                                                                           Pulse.Lib.PCM.Map.map Prims.nat
;                                                                             (Pulse.Lib.PCM.Fraction.fractional
;                                                                                 (FStar.Pervasives.Native.option
;                                                                                     a))).
;                                                                           Pulse.Lib.GhostFractionalTable.singleton
;                                                                             i
;                                                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                                                             r0 ==
;                                                                           any_result ==>
;                                                                           (forall (return_val:
;                                                                               Pulse.Lib.PCM.Map.map Prims.nat
;                                                                                 (Pulse.Lib.PCM.Fraction.fractional
;                                                                                     (FStar.Pervasives.Native.option
;                                                                                         a))).
;                                                                               return_val ==
;                                                                               Pulse.Lib.GhostFractionalTable.singleton
;                                                                                 i
;                                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                                 r0 ==>
;                                                                               Pulse.Lib.GhostFractionalTable.singleton
;                                                                                 i
;                                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                                 r0 ==
;                                                                               return_val ==>
;                                                                               (forall (any_result:
;                                                                                   FStar.Map.t Prims.nat
;                                                                                     (Pulse.Lib.PCM.Fraction.fractional
;                                                                                         (FStar.Pervasives.Native.option
;                                                                                             a))).
;                                                                                   FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                                                         i
;                                                                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                                                                         r0)
;                                                                                     i
;                                                                                     (FStar.Pervasives.Native.Some
;                                                                                       (r1,
;                                                                                       1.0R)) ==
;                                                                                   any_result ==>
;                                                                                   FStar.Set.equal (FStar.Map.domain
;                                                                                         (FStar.Map.upd
;                                                                                             (Pulse.Lib.GhostFractionalTable.singleton
;                                                                                                 i
;                                                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                                                 r0)
;                                                                                             i
;                                                                                             (FStar.Pervasives.Native.Some
;                                                                                               (r1,
;                                                                                               1.0R))
;                                                                                         ))
;                                                                                     (FStar.Set.complement
;                                                                                         FStar.Set.empty
;                                                                                       ))))))))))))))
;                           )))))) /\
;       Prims.hasEq Prims.nat /\
;       (forall (any_result: Type0).
;           Prims.nat == any_result ==>
;           Prims.hasEq Prims.nat /\
;           (forall (any_result: Type0).
;               Prims.nat == any_result ==>
;               (forall (any_result: Type).
;                   Pulse.Lib.PCM.Map.map Prims.nat
;                     (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a)) ==
;                   any_result ==>
;                   (forall (any_result:
;                       FStar.Ghost.erased (Pulse.Lib.PCM.Map.map Prims.nat
;                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option a))))
;                     .
;                       Pulse.Lib.GhostFractionalTable.singleton i
;                         Pulse.Lib.GhostFractionalTable.full_perm
;                         r0 ==
;                       any_result ==>
;                       FStar.Map.sel (Pulse.Lib.GhostFractionalTable.singleton i
;                             Pulse.Lib.GhostFractionalTable.full_perm
;                             r0)
;                         i ==
;                       FStar.Pervasives.Native.Some (r0, 1.0R) /\
;                       (forall (any_result: Prims.nat).
;                           i == any_result ==>
;                           (forall (any_result:
;                               FStar.PCM.frame_preserving_upd (Pulse.Lib.PCM.Map.pointwise Prims.nat
;                                     Pulse.Lib.PCM.Fraction.pcm_frac)
;                                 (Pulse.Lib.GhostFractionalTable.singleton i
;                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                     r0)
;                                 (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton i
;                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                         r0)
;                                     i
;                                     (FStar.Pervasives.Native.Some (r1, 1.0R)))).
;                               Pulse.Lib.PCM.Map.lift_frame_preserving_upd (FStar.Pervasives.Native.Some
;                                   (r0,
;                                   1.0R))
;                                 (FStar.Pervasives.Native.Some (r1, 1.0R))
;                                 b
;                                 (Pulse.Lib.GhostFractionalTable.singleton i
;                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                     r0)
;                                 i ==
;                               any_result ==>
;                               Prims.hasEq Prims.nat /\
;                               (forall (any_result: Type0).
;                                   Prims.nat == any_result ==>
;                                   Prims.hasEq Prims.nat /\
;                                   (forall (any_result: Type0).
;                                       Prims.nat == any_result ==>
;                                       (forall (any_result:
;                                           FStar.Map.t Prims.nat
;                                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                     a))).
;                                           FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton i
;                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                 r0)
;                                             i
;                                             (FStar.Pervasives.Native.Some
;                                               (r1,
;                                               Pulse.Lib.GhostFractionalTable.full_perm)) ==
;                                           any_result ==>
;                                           (forall (any_result: Prims.prop).
;                                               FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton
;                                                     i
;                                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                                     r1)
;                                                 (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                         i
;                                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                                         r0)
;                                                     i
;                                                     (FStar.Pervasives.Native.Some
;                                                       (r1,
;                                                       Pulse.Lib.GhostFractionalTable.full_perm))) ==
;                                               any_result ==>
;                                               FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton
;                                                     i
;                                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                                     r1)
;                                                 (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                         i
;                                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                                         r0)
;                                                     i
;                                                     (FStar.Pervasives.Native.Some
;                                                       (r1,
;                                                       Pulse.Lib.GhostFractionalTable.full_perm))) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton
;                                                         i
;                                                         Pulse.Lib.GhostFractionalTable.full_perm
;                                                         r1)
;                                                     (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                             i
;                                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                                             r0)
;                                                         i
;                                                         (FStar.Pervasives.Native.Some
;                                                           (r1,
;                                                           Pulse.Lib.GhostFractionalTable.full_perm))
;                                                     ) ==>
;                                                   (forall (v:
;                                                       Pulse.Lib.PCM.Map.map Prims.nat
;                                                         (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                 a))).
;                                                       (Pulse.Lib.GhostFractionalTable.a_map a)
;                                                         .refine v /\
;                                                       FStar.PCM.compatible (Pulse.Lib.GhostFractionalTable.a_map
;                                                             a)
;                                                         (Pulse.Lib.GhostFractionalTable.singleton i
;                                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                                             r0)
;                                                         v ==>
;                                                       (Pulse.Lib.PCM.Map.pointwise Prims.nat
;                                                           Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                         .refine v /\
;                                                       FStar.PCM.compatible (Pulse.Lib.PCM.Map.pointwise
;                                                             Prims.nat
;                                                             Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                         (Pulse.Lib.GhostFractionalTable.singleton i
;                                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                                             r0)
;                                                         v) /\
;                                                   (forall (v:
;                                                       Pulse.Lib.PCM.Map.map Prims.nat
;                                                         (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                 a))
;                                                         { (Pulse.Lib.PCM.Map.pointwise Prims.nat
;                                                               Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                             .refine v /\
;                                                           FStar.PCM.compatible (Pulse.Lib.PCM.Map.pointwise
;                                                                 Prims.nat
;                                                                 Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                             (Pulse.Lib.GhostFractionalTable.singleton
;                                                                 i
;                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                 r0)
;                                                             v })
;                                                       (v_new:
;                                                       Pulse.Lib.PCM.Map.map Prims.nat
;                                                         (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                 a))).
;                                                       (Pulse.Lib.PCM.Map.pointwise Prims.nat
;                                                           Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                         .refine v_new /\
;                                                       FStar.PCM.compatible (Pulse.Lib.PCM.Map.pointwise
;                                                             Prims.nat
;                                                             Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                         (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                                 i
;                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                 r0)
;                                                             i
;                                                             (FStar.Pervasives.Native.Some (r1, 1.0R)
;                                                             ))
;                                                         v_new /\
;                                                       (forall (frame:
;                                                           Pulse.Lib.PCM.Map.map Prims.nat
;                                                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                     a))
;                                                             { FStar.PCM.composable (Pulse.Lib.PCM.Map.pointwise
;                                                                     Prims.nat
;                                                                     Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                                 (Pulse.Lib.GhostFractionalTable.singleton
;                                                                     i
;                                                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                                                     r0)
;                                                                 frame }).
;                                                           {:pattern
; 
;                                                             FStar.PCM.composable (Pulse.Lib.PCM.Map.pointwise
;                                                                   Prims.nat
;                                                                   Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                               (Pulse.Lib.GhostFractionalTable.singleton
;                                                                   i
;                                                                   Pulse.Lib.GhostFractionalTable.full_perm
;                                                                   r0)
;                                                               frame}
;                                                           FStar.PCM.composable (Pulse.Lib.PCM.Map.pointwise
;                                                                 Prims.nat
;                                                                 Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                             (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                                     i
;                                                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                                                     r0)
;                                                                 i
;                                                                 (FStar.Pervasives.Native.Some
;                                                                   (r1,
;                                                                   1.0R)))
;                                                             frame /\
;                                                           (FStar.PCM.op (Pulse.Lib.PCM.Map.pointwise
;                                                                   Prims.nat
;                                                                   Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                               (Pulse.Lib.GhostFractionalTable.singleton
;                                                                   i
;                                                                   Pulse.Lib.GhostFractionalTable.full_perm
;                                                                   r0)
;                                                               frame ==
;                                                             v ==>
;                                                             FStar.PCM.op (Pulse.Lib.PCM.Map.pointwise
;                                                                   Prims.nat
;                                                                   Pulse.Lib.PCM.Fraction.pcm_frac)
;                                                               (FStar.Map.upd (Pulse.Lib.GhostFractionalTable.singleton
;                                                                       i
;                                                                       Pulse.Lib.GhostFractionalTable.full_perm
;                                                                       r0)
;                                                                   i
;                                                                   (FStar.Pervasives.Native.Some
;                                                                     (r1,
;                                                                     1.0R)))
;                                                               frame ==
;                                                             v_new)) ==>
;                                                       (Pulse.Lib.GhostFractionalTable.a_map a)
;                                                         .refine v_new /\
;                                                       FStar.PCM.compatible (Pulse.Lib.GhostFractionalTable.a_map
;                                                             a)
;                                                         (Pulse.Lib.GhostFractionalTable.singleton i
;                                                             Pulse.Lib.GhostFractionalTable.full_perm
;                                                             r1)
;                                                         v_new /\
;                                                       (forall (frame:
;                                                           Pulse.Lib.PCM.Map.map Prims.nat
;                                                             (Pulse.Lib.PCM.Fraction.fractional (FStar.Pervasives.Native.option
;                                                                     a))
;                                                             { FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map
;                                                                     a)
;                                                                 (Pulse.Lib.GhostFractionalTable.singleton
;                                                                     i
;                                                                     Pulse.Lib.GhostFractionalTable.full_perm
;                                                                     r0)
;                                                                 frame }).
;                                                           {:pattern
; 
;                                                             FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map
;                                                                   a)
;                                                               (Pulse.Lib.GhostFractionalTable.singleton
;                                                                   i
;                                                                   Pulse.Lib.GhostFractionalTable.full_perm
;                                                                   r0)
;                                                               frame}
;                                                           FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map
;                                                                 a)
;                                                             (Pulse.Lib.GhostFractionalTable.singleton
;                                                                 i
;                                                                 Pulse.Lib.GhostFractionalTable.full_perm
;                                                                 r1)
;                                                             frame /\
;                                                           (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map
;                                                                   a)
;                                                               (Pulse.Lib.GhostFractionalTable.singleton
;                                                                   i
;                                                                   Pulse.Lib.GhostFractionalTable.full_perm
;                                                                   r0)
;                                                               frame ==
;                                                             v ==>
;                                                             FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map
;                                                                   a)
;                                                               (Pulse.Lib.GhostFractionalTable.singleton
;                                                                   i
;                                                                   Pulse.Lib.GhostFractionalTable.full_perm
;                                                                   r1)
;                                                               frame ==
;                                                             v_new)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fp_upd_singleton’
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
       (HasType @x0 (Tm_type uu___438))
       (HasType @x1 Prims.nat)
       (HasType @x2 (FStar.Pervasives.Native.option uu___438 @x0))
       (HasType @x3 (FStar.Pervasives.Native.option uu___438 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostFractionalTable.fst(59,5-68,4)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(59,5-59,10)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType
            @x4
            (FStar.PCM.frame_preserving_upd
             uu___438
             (Pulse.Lib.PCM.Fraction.fractional
              uu___438
              (FStar.Pervasives.Native.option uu___438 @x0))
             (Pulse.Lib.PCM.Fraction.pcm_frac uu___438 (FStar.Pervasives.Native.option uu___438 @x0))
             (FStar.Pervasives.Native.Some
              uu___438
              (FStar.Pervasives.Native.tuple2
               uu___438
               U_zero
               (FStar.Pervasives.Native.option uu___438 @x0)
               PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___438
               U_zero
               (FStar.Pervasives.Native.option uu___438 @x0)
               PulseCore.FractionalPermission.perm
               @x2
               (BoxReal 1.0)))
             (FStar.Pervasives.Native.Some
              uu___438
              (FStar.Pervasives.Native.tuple2
               uu___438
               U_zero
               (FStar.Pervasives.Native.option uu___438 @x0)
               PulseCore.FractionalPermission.perm)
              (FStar.Pervasives.Native.Mktuple2
               uu___438
               U_zero
               (FStar.Pervasives.Native.option uu___438 @x0)
               PulseCore.FractionalPermission.perm
               @x3
               (BoxReal 1.0)))))
           ;; def=Pulse.Lib.GhostFractionalTable.fst(62,6-62,43); use=Pulse.Lib.GhostFractionalTable.fst(62,6-62,43)
           (=
            (Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd
             uu___438
             (FStar.Pervasives.Native.option uu___438 @x0)
             (FStar.Ghost.hide uu___438 (FStar.Pervasives.Native.option uu___438 @x0) @x2)
             @x3)
            @x4))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
          (and
           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
           (or
            label_2
            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
             (Prims.hasEq U_zero Prims.nat)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
               (= Prims.nat @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_type uu___438))
                  ;; def=FStar.PCM.fst(153,28-153,29); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                  (=
                   (Pulse.Lib.PCM.Map.map
                    uu___438
                    Prims.nat
                    (Pulse.Lib.PCM.Fraction.fractional
                     uu___438
                     (FStar.Pervasives.Native.option uu___438 @x0)))
                   @x6))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                 (and
                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                  (or
                   label_3
                   ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                   (Valid
                    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                    (Prims.hasEq U_zero Prims.nat)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_type U_zero))
                      ;; def=Pulse.Lib.PCM.Map.fst(161,22-161,23); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                      (= Prims.nat @x7))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (FStar.PCM.pcm
                           uu___438
                           (Pulse.Lib.PCM.Map.map
                            uu___438
                            Prims.nat
                            (Pulse.Lib.PCM.Fraction.fractional
                             uu___438
                             (FStar.Pervasives.Native.option uu___438 @x0)))))
                         ;; def=FStar.PCM.fst(153,41-153,42); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                         (=
                          (Pulse.Lib.PCM.Map.pointwise
                           uu___438
                           (Pulse.Lib.PCM.Fraction.fractional
                            uu___438
                            (FStar.Pervasives.Native.option uu___438 @x0))
                           Prims.nat
                           (Pulse.Lib.PCM.Fraction.pcm_frac
                            uu___438
                            (FStar.Pervasives.Native.option uu___438 @x0)))
                          @x8))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                        (and
                         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                         (or
                          label_4
                          ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                          (Valid
                           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                           (Prims.hasEq U_zero Prims.nat)))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 (Tm_type U_zero))
                             ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                             (= Prims.nat @x9))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType @x10 (Tm_type uu___438))
                                ;; def=FStar.Ghost.fsti(53,13-53,14); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                (=
                                 (Pulse.Lib.PCM.Map.map
                                  uu___438
                                  Prims.nat
                                  (Pulse.Lib.PCM.Fraction.fractional
                                   uu___438
                                   (FStar.Pervasives.Native.option uu___438 @x0)))
                                 @x10))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                               (and
                                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                (or
                                 label_5
                                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                 (Valid
                                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                  (Prims.hasEq U_zero Prims.nat)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Tm_type U_zero))
                                    ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                    (= Prims.nat @x11))
                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 (Tm_type uu___438))
                                       ;; def=FStar.Ghost.fsti(55,11-55,12); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                       (=
                                        (Pulse.Lib.PCM.Map.map
                                         uu___438
                                         Prims.nat
                                         (Pulse.Lib.PCM.Fraction.fractional
                                          uu___438
                                          (FStar.Pervasives.Native.option uu___438 @x0)))
                                        @x12))
                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x13
                                           (FStar.Ghost.erased
                                            uu___438
                                            (Pulse.Lib.PCM.Map.map
                                             uu___438
                                             Prims.nat
                                             (Pulse.Lib.PCM.Fraction.fractional
                                              uu___438
                                              (FStar.Pervasives.Native.option uu___438 @x0)))))
                                          ;; def=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                          (=
                                           (FStar.Ghost.hide
                                            uu___438
                                            (Pulse.Lib.PCM.Map.map
                                             uu___438
                                             Prims.nat
                                             (Pulse.Lib.PCM.Fraction.fractional
                                              uu___438
                                              (FStar.Pervasives.Native.option uu___438 @x0)))
                                            (Pulse.Lib.GhostFractionalTable.singleton
                                             uu___438
                                             @x0
                                             @x1
                                             (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                             @x2))
                                           @x13))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                         (forall ((@x14 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x14
                                              (Pulse.Lib.PCM.Map.map
                                               uu___438
                                               Prims.nat
                                               (Pulse.Lib.PCM.Fraction.fractional
                                                uu___438
                                                (FStar.Pervasives.Native.option uu___438 @x0))))
                                             ;; def=FStar.PCM.fst(153,51-153,52); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                             (=
                                              (Pulse.Lib.GhostFractionalTable.singleton
                                               uu___438
                                               @x0
                                               @x1
                                               (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                               @x2)
                                              @x14))
                                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                            (and
                                             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                             (or
                                              label_6
                                              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                              (Valid
                                               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                               (Prims.hasEq U_zero Prims.nat)))
                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x15 (Tm_type U_zero))
                                                 ;; def=FStar.Map.fsti(42,10-42,13); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                 (= Prims.nat @x15))
                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                (and
                                                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                 (or
                                                  label_7
                                                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                  (Valid
                                                   ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                   (Prims.hasEq U_zero Prims.nat)))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                 (forall ((@x16 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x16 (Tm_type U_zero))
                                                     ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                     (= Prims.nat @x16))
                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                    (forall ((@x17 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x17 (Tm_type uu___438))
                                                        ;; def=FStar.Ghost.fsti(53,13-53,14); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                        (=
                                                         (Pulse.Lib.PCM.Map.map
                                                          uu___438
                                                          Prims.nat
                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)))
                                                         @x17))
                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                       (and
                                                        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                        (or
                                                         label_8
                                                         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                         (Valid
                                                          ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                          (Prims.hasEq U_zero Prims.nat)))
                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                        (forall ((@x18 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x18 (Tm_type U_zero))
                                                            ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                            (= Prims.nat @x18))
                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                           (forall ((@x19 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x19 (Tm_type uu___438))
                                                               ;; def=FStar.Ghost.fsti(55,11-55,12); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                               (=
                                                                (Pulse.Lib.PCM.Map.map
                                                                 uu___438
                                                                 Prims.nat
                                                                 (Pulse.Lib.PCM.Fraction.fractional
                                                                  uu___438
                                                                  (FStar.Pervasives.Native.option
                                                                   uu___438
                                                                   @x0)))
                                                                @x19))
                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                              (forall ((@x20 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x20
                                                                   (FStar.Ghost.erased
                                                                    uu___438
                                                                    (Pulse.Lib.PCM.Map.map
                                                                     uu___438
                                                                     Prims.nat
                                                                     (Pulse.Lib.PCM.Fraction.fractional
                                                                      uu___438
                                                                      (FStar.Pervasives.Native.option
                                                                       uu___438
                                                                       @x0)))))
                                                                  ;; def=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                  (=
                                                                   (FStar.Ghost.hide
                                                                    uu___438
                                                                    (Pulse.Lib.PCM.Map.map
                                                                     uu___438
                                                                     Prims.nat
                                                                     (Pulse.Lib.PCM.Fraction.fractional
                                                                      uu___438
                                                                      (FStar.Pervasives.Native.option
                                                                       uu___438
                                                                       @x0)))
                                                                    (Pulse.Lib.GhostFractionalTable.singleton
                                                                     uu___438
                                                                     @x0
                                                                     @x1
                                                                     (Pulse.Lib.GhostFractionalTable.full_perm
                                                                      Dummy_value)
                                                                     @x2))
                                                                   @x20))
                                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                 (forall ((@x21 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x21
                                                                      (Pulse.Lib.PCM.Map.map
                                                                       uu___438
                                                                       Prims.nat
                                                                       (Pulse.Lib.PCM.Fraction.fractional
                                                                        uu___438
                                                                        (FStar.Pervasives.Native.option
                                                                         uu___438
                                                                         @x0))))
                                                                     ;; def=Pulse.Lib.PCM.Map.fst(285,31-285,57); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                                     (=
                                                                      (Pulse.Lib.GhostFractionalTable.singleton
                                                                       uu___438
                                                                       @x0
                                                                       @x1
                                                                       (Pulse.Lib.GhostFractionalTable.full_perm
                                                                        Dummy_value)
                                                                       @x2)
                                                                      @x21))
                                                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                    (forall ((@x22 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x22
                                                                         (Pulse.Lib.PCM.Map.map
                                                                          uu___438
                                                                          Prims.nat
                                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                                           uu___438
                                                                           (FStar.Pervasives.Native.option
                                                                            uu___438
                                                                            @x0))))
                                                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                        (=
                                                                         @x22
                                                                         (Pulse.Lib.GhostFractionalTable.singleton
                                                                          uu___438
                                                                          @x0
                                                                          @x1
                                                                          (Pulse.Lib.GhostFractionalTable.full_perm
                                                                           Dummy_value)
                                                                          @x2))
                                                                        ;; def=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                        (=
                                                                         (Pulse.Lib.GhostFractionalTable.singleton
                                                                          uu___438
                                                                          @x0
                                                                          @x1
                                                                          (Pulse.Lib.GhostFractionalTable.full_perm
                                                                           Dummy_value)
                                                                          @x2)
                                                                         @x22))
                                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,46-68,4)
                                                                       (forall ((@x23 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x23
                                                                            (FStar.Map.t
                                                                             uu___438
                                                                             Prims.nat
                                                                             (Pulse.Lib.PCM.Fraction.fractional
                                                                              uu___438
                                                                              (FStar.Pervasives.Native.option
                                                                               uu___438
                                                                               @x0))))
                                                                           ;; def=Pulse.Lib.PCM.Map.fst(162,8-287,63); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                                           (=
                                                                            (FStar.Map.upd
                                                                             uu___438
                                                                             Prims.nat
                                                                             (Pulse.Lib.PCM.Fraction.fractional
                                                                              uu___438
                                                                              (FStar.Pervasives.Native.option
                                                                               uu___438
                                                                               @x0))
                                                                             (Pulse.Lib.GhostFractionalTable.singleton
                                                                              uu___438
                                                                              @x0
                                                                              @x1
                                                                              (Pulse.Lib.GhostFractionalTable.full_perm
                                                                               Dummy_value)
                                                                              @x2)
                                                                             @x1
                                                                             (FStar.Pervasives.Native.Some
                                                                              uu___438
                                                                              (FStar.Pervasives.Native.tuple2
                                                                               uu___438
                                                                               U_zero
                                                                               (FStar.Pervasives.Native.option
                                                                                uu___438
                                                                                @x0)
                                                                               PulseCore.FractionalPermission.perm)
                                                                              (FStar.Pervasives.Native.Mktuple2
                                                                               uu___438
                                                                               U_zero
                                                                               (FStar.Pervasives.Native.option
                                                                                uu___438
                                                                                @x0)
                                                                               PulseCore.FractionalPermission.perm
                                                                               @x3
                                                                               (BoxReal 1.0))))
                                                                            @x23))
                                                                          ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                                          (or
                                                                           label_9
                                                                           ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                                           (Valid
                                                                            ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                                                                            (FStar.Set.equal
                                                                             Prims.nat
                                                                             (FStar.Map.domain
                                                                              uu___438
                                                                              Prims.nat
                                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                                               uu___438
                                                                               (FStar.Pervasives.Native.option
                                                                                uu___438
                                                                                @x0))
                                                                              (FStar.Map.upd
                                                                               uu___438
                                                                               Prims.nat
                                                                               (Pulse.Lib.PCM.Fraction.fractional
                                                                                uu___438
                                                                                (FStar.Pervasives.Native.option
                                                                                 uu___438
                                                                                 @x0))
                                                                               (Pulse.Lib.GhostFractionalTable.singleton
                                                                                uu___438
                                                                                @x0
                                                                                @x1
                                                                                (Pulse.Lib.GhostFractionalTable.full_perm
                                                                                 Dummy_value)
                                                                                @x2)
                                                                               @x1
                                                                               (FStar.Pervasives.Native.Some
                                                                                uu___438
                                                                                (FStar.Pervasives.Native.tuple2
                                                                                 uu___438
                                                                                 U_zero
                                                                                 (FStar.Pervasives.Native.option
                                                                                  uu___438
                                                                                  @x0)
                                                                                 PulseCore.FractionalPermission.perm)
                                                                                (FStar.Pervasives.Native.Mktuple2
                                                                                 uu___438
                                                                                 U_zero
                                                                                 (FStar.Pervasives.Native.option
                                                                                  uu___438
                                                                                  @x0)
                                                                                 PulseCore.FractionalPermission.perm
                                                                                 @x3
                                                                                 (BoxReal 1.0)))))
                                                                             (FStar.Set.complement
                                                                              Prims.nat
                                                                              (FStar.Set.empty
                                                                               Prims.nat))))))
                                                                         :qid @query.20)))
                                                                      :qid @query.19)))
                                                                   :qid @query.18)))
                                                                :qid @query.17)))
                                                             :qid @query.16)))
                                                          :qid @query.15))))
                                                      :qid @query.14)))
                                                   :qid @query.13))))
                                               :qid @query.12))))
                                           :qid @query.11)))
                                        :qid @query.10)))
                                     :qid @query.9)))
                                  :qid @query.8))))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))
           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(27,2-27,9)
           (or
            label_10
            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
             (Prims.hasEq U_zero Prims.nat)))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Pulse.Lib.PCM.Map.fst(282,34-282,35); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
               (= Prims.nat @x5))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
              (and
               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
               (or
                label_11
                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(63,14-63,39)
                 (Prims.hasEq U_zero Prims.nat)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Tm_type U_zero))
                   ;; def=Pulse.Lib.PCM.Map.fst(33,9-33,10); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                   (= Prims.nat @x6))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_type uu___438))
                      ;; def=FStar.Ghost.fsti(55,11-55,12); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                      (=
                       (Pulse.Lib.PCM.Map.map
                        uu___438
                        Prims.nat
                        (Pulse.Lib.PCM.Fraction.fractional
                         uu___438
                         (FStar.Pervasives.Native.option uu___438 @x0)))
                       @x7))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (FStar.Ghost.erased
                           uu___438
                           (Pulse.Lib.PCM.Map.map
                            uu___438
                            Prims.nat
                            (Pulse.Lib.PCM.Fraction.fractional
                             uu___438
                             (FStar.Pervasives.Native.option uu___438 @x0)))))
                         ;; def=Pulse.Lib.PCM.Map.fst(285,31-285,33); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                         (=
                          (FStar.Ghost.hide
                           uu___438
                           (Pulse.Lib.PCM.Map.map
                            uu___438
                            Prims.nat
                            (Pulse.Lib.PCM.Fraction.fractional
                             uu___438
                             (FStar.Pervasives.Native.option uu___438 @x0)))
                           (Pulse.Lib.GhostFractionalTable.singleton
                            uu___438
                            @x0
                            @x1
                            (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                            @x2))
                          @x8))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                        (and
                         ;; def=Pulse.Lib.PCM.Map.fst(286,39-286,72); use=Pulse.Lib.GhostFractionalTable.fst(63,74-63,75)
                         (or
                          label_12
                          ;; def=Pulse.Lib.PCM.Map.fst(286,39-286,72); use=Pulse.Lib.GhostFractionalTable.fst(63,74-63,75)
                          (=
                           (FStar.Map.sel
                            uu___438
                            Prims.nat
                            (Pulse.Lib.PCM.Fraction.fractional
                             uu___438
                             (FStar.Pervasives.Native.option uu___438 @x0))
                            (Pulse.Lib.GhostFractionalTable.singleton
                             uu___438
                             @x0
                             @x1
                             (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                             @x2)
                            @x1)
                           (FStar.Pervasives.Native.Some
                            uu___438
                            (FStar.Pervasives.Native.tuple2
                             uu___438
                             U_zero
                             (FStar.Pervasives.Native.option uu___438 @x0)
                             PulseCore.FractionalPermission.perm)
                            (FStar.Pervasives.Native.Mktuple2
                             uu___438
                             U_zero
                             (FStar.Pervasives.Native.option uu___438 @x0)
                             PulseCore.FractionalPermission.perm
                             @x2
                             (BoxReal 1.0)))))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 Prims.nat)
                             ;; def=Pulse.Lib.PCM.Map.fst(286,31-286,34); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                             (= @x1 @x9))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x10
                                 (FStar.PCM.frame_preserving_upd
                                  uu___438
                                  (Pulse.Lib.PCM.Map.map
                                   uu___438
                                   Prims.nat
                                   (Pulse.Lib.PCM.Fraction.fractional
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0)))
                                  (Pulse.Lib.PCM.Map.pointwise
                                   uu___438
                                   (Pulse.Lib.PCM.Fraction.fractional
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0))
                                   Prims.nat
                                   (Pulse.Lib.PCM.Fraction.pcm_frac
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0)))
                                  (Pulse.Lib.GhostFractionalTable.singleton
                                   uu___438
                                   @x0
                                   @x1
                                   (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                   @x2)
                                  (FStar.Map.upd
                                   uu___438
                                   Prims.nat
                                   (Pulse.Lib.PCM.Fraction.fractional
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0))
                                   (Pulse.Lib.GhostFractionalTable.singleton
                                    uu___438
                                    @x0
                                    @x1
                                    (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                    @x2)
                                   @x1
                                   (FStar.Pervasives.Native.Some
                                    uu___438
                                    (FStar.Pervasives.Native.tuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm)
                                    (FStar.Pervasives.Native.Mktuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm
                                     @x3
                                     (BoxReal 1.0))))))
                                ;; def=Pulse.Lib.GhostFractionalTable.fst(63,6-63,75); use=Pulse.Lib.GhostFractionalTable.fst(63,6-63,75)
                                (=
                                 (Pulse.Lib.PCM.Map.lift_frame_preserving_upd
                                  uu___438
                                  (Pulse.Lib.PCM.Fraction.fractional
                                   uu___438
                                   (FStar.Pervasives.Native.option uu___438 @x0))
                                  Prims.nat
                                  (Pulse.Lib.PCM.Fraction.pcm_frac
                                   uu___438
                                   (FStar.Pervasives.Native.option uu___438 @x0))
                                  (FStar.Ghost.hide
                                   uu___438
                                   (Pulse.Lib.PCM.Fraction.fractional
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0))
                                   (FStar.Pervasives.Native.Some
                                    uu___438
                                    (FStar.Pervasives.Native.tuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm)
                                    (FStar.Pervasives.Native.Mktuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm
                                     @x2
                                     (BoxReal 1.0))))
                                  (FStar.Ghost.hide
                                   uu___438
                                   (Pulse.Lib.PCM.Fraction.fractional
                                    uu___438
                                    (FStar.Pervasives.Native.option uu___438 @x0))
                                   (FStar.Pervasives.Native.Some
                                    uu___438
                                    (FStar.Pervasives.Native.tuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm)
                                    (FStar.Pervasives.Native.Mktuple2
                                     uu___438
                                     U_zero
                                     (FStar.Pervasives.Native.option uu___438 @x0)
                                     PulseCore.FractionalPermission.perm
                                     @x3
                                     (BoxReal 1.0))))
                                  @x4
                                  (FStar.Ghost.hide
                                   uu___438
                                   (Pulse.Lib.PCM.Map.map
                                    uu___438
                                    Prims.nat
                                    (Pulse.Lib.PCM.Fraction.fractional
                                     uu___438
                                     (FStar.Pervasives.Native.option uu___438 @x0)))
                                   (Pulse.Lib.GhostFractionalTable.singleton
                                    uu___438
                                    @x0
                                    @x1
                                    (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                    @x2))
                                  @x1)
                                 @x10))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                               (and
                                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(8,23-8,26)
                                (or
                                 label_13
                                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                 (Valid
                                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                  (Prims.hasEq U_zero Prims.nat)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Tm_type U_zero))
                                    ;; def=FStar.Map.fsti(167,12-167,15); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                    (= Prims.nat @x11))
                                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                   (and
                                    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(8,23-8,26)
                                    (or
                                     label_14
                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                     (Valid
                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                      (Prims.hasEq U_zero Prims.nat)))
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 (Tm_type U_zero))
                                        ;; def=FStar.Map.fsti(42,10-42,13); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                        (= Prims.nat @x12))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x13
                                            (FStar.Map.t
                                             uu___438
                                             Prims.nat
                                             (Pulse.Lib.PCM.Fraction.fractional
                                              uu___438
                                              (FStar.Pervasives.Native.option uu___438 @x0))))
                                           ;; def=FStar.Map.fsti(167,56-167,58); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                           (=
                                            (FStar.Map.upd
                                             uu___438
                                             Prims.nat
                                             (Pulse.Lib.PCM.Fraction.fractional
                                              uu___438
                                              (FStar.Pervasives.Native.option uu___438 @x0))
                                             (Pulse.Lib.GhostFractionalTable.singleton
                                              uu___438
                                              @x0
                                              @x1
                                              (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
                                              @x2)
                                             @x1
                                             (FStar.Pervasives.Native.Some
                                              uu___438
                                              (FStar.Pervasives.Native.tuple2
                                               uu___438
                                               U_zero
                                               (FStar.Pervasives.Native.option uu___438 @x0)
                                               PulseCore.FractionalPermission.perm)
                                              (FStar.Pervasives.Native.Mktuple2
                                               uu___438
                                               U_zero
                                               (FStar.Pervasives.Native.option uu___438 @x0)
                                               PulseCore.FractionalPermission.perm
                                               @x3
                                               (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value))))
                                            @x13))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType @x14 Prims.prop)
                                              ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.GhostFractionalTable.fst(62,1-68,4)
                                              (=
                                               (FStar.Map.equal
                                                uu___438
                                                Prims.nat
                                                (Pulse.Lib.PCM.Fraction.fractional
                                                 uu___438
                                                 (FStar.Pervasives.Native.option uu___438 @x0))
                                                (Pulse.Lib.GhostFractionalTable.singleton
                                                 uu___438
                                                 @x0
                                                 @x1
                                                 (Pulse.Lib.GhostFractionalTable.full_perm
                                                  Dummy_value)
                                                 @x3)
                                                (FStar.Map.upd
                                                 uu___438
                                                 Prims.nat
                                                 (Pulse.Lib.PCM.Fraction.fractional
                                                  uu___438
                                                  (FStar.Pervasives.Native.option uu___438 @x0))
                                                 (Pulse.Lib.GhostFractionalTable.singleton
                                                  uu___438
                                                  @x0
                                                  @x1
                                                  (Pulse.Lib.GhostFractionalTable.full_perm
                                                   Dummy_value)
                                                  @x2)
                                                 @x1
                                                 (FStar.Pervasives.Native.Some
                                                  uu___438
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___438
                                                   U_zero
                                                   (FStar.Pervasives.Native.option uu___438 @x0)
                                                   PulseCore.FractionalPermission.perm)
                                                  (FStar.Pervasives.Native.Mktuple2
                                                   uu___438
                                                   U_zero
                                                   (FStar.Pervasives.Native.option uu___438 @x0)
                                                   PulseCore.FractionalPermission.perm
                                                   @x3
                                                   (Pulse.Lib.GhostFractionalTable.full_perm
                                                    Dummy_value)))))
                                               @x14))
                                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                             (and
                                              ;; def=Pulse.Lib.GhostFractionalTable.fst(64,9-67,3); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                              (or
                                               label_15
                                               ;; def=Pulse.Lib.GhostFractionalTable.fst(64,9-67,3); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                               (Valid
                                                ;; def=Pulse.Lib.GhostFractionalTable.fst(64,9-67,3); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                                (FStar.Map.equal
                                                 uu___438
                                                 Prims.nat
                                                 (Pulse.Lib.PCM.Fraction.fractional
                                                  uu___438
                                                  (FStar.Pervasives.Native.option uu___438 @x0))
                                                 (Pulse.Lib.GhostFractionalTable.singleton
                                                  uu___438
                                                  @x0
                                                  @x1
                                                  (Pulse.Lib.GhostFractionalTable.full_perm
                                                   Dummy_value)
                                                  @x3)
                                                 (FStar.Map.upd
                                                  uu___438
                                                  Prims.nat
                                                  (Pulse.Lib.PCM.Fraction.fractional
                                                   uu___438
                                                   (FStar.Pervasives.Native.option uu___438 @x0))
                                                  (Pulse.Lib.GhostFractionalTable.singleton
                                                   uu___438
                                                   @x0
                                                   @x1
                                                   (Pulse.Lib.GhostFractionalTable.full_perm
                                                    Dummy_value)
                                                   @x2)
                                                  @x1
                                                  (FStar.Pervasives.Native.Some
                                                   uu___438
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___438
                                                    U_zero
                                                    (FStar.Pervasives.Native.option uu___438 @x0)
                                                    PulseCore.FractionalPermission.perm)
                                                   (FStar.Pervasives.Native.Mktuple2
                                                    uu___438
                                                    U_zero
                                                    (FStar.Pervasives.Native.option uu___438 @x0)
                                                    PulseCore.FractionalPermission.perm
                                                    @x3
                                                    (Pulse.Lib.GhostFractionalTable.full_perm
                                                     Dummy_value)))))))
                                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x15 Prims.unit)
                                                  ;; def=Pulse.Lib.GhostFractionalTable.fst(64,9-67,3); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                                  (Valid
                                                   ;; def=Pulse.Lib.GhostFractionalTable.fst(64,9-67,3); use=Pulse.Lib.GhostFractionalTable.fst(64,2-64,8)
                                                   (FStar.Map.equal
                                                    uu___438
                                                    Prims.nat
                                                    (Pulse.Lib.PCM.Fraction.fractional
                                                     uu___438
                                                     (FStar.Pervasives.Native.option uu___438 @x0))
                                                    (Pulse.Lib.GhostFractionalTable.singleton
                                                     uu___438
                                                     @x0
                                                     @x1
                                                     (Pulse.Lib.GhostFractionalTable.full_perm
                                                      Dummy_value)
                                                     @x3)
                                                    (FStar.Map.upd
                                                     uu___438
                                                     Prims.nat
                                                     (Pulse.Lib.PCM.Fraction.fractional
                                                      uu___438
                                                      (FStar.Pervasives.Native.option uu___438 @x0))
                                                     (Pulse.Lib.GhostFractionalTable.singleton
                                                      uu___438
                                                      @x0
                                                      @x1
                                                      (Pulse.Lib.GhostFractionalTable.full_perm
                                                       Dummy_value)
                                                      @x2)
                                                     @x1
                                                     (FStar.Pervasives.Native.Some
                                                      uu___438
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___438
                                                       U_zero
                                                       (FStar.Pervasives.Native.option uu___438 @x0)
                                                       PulseCore.FractionalPermission.perm)
                                                      (FStar.Pervasives.Native.Mktuple2
                                                       uu___438
                                                       U_zero
                                                       (FStar.Pervasives.Native.option uu___438 @x0)
                                                       PulseCore.FractionalPermission.perm
                                                       @x3
                                                       (Pulse.Lib.GhostFractionalTable.full_perm
                                                        Dummy_value)))))))
                                                 ;; def=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                 (and
                                                  ;; def=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x16
                                                       (Pulse.Lib.PCM.Map.map
                                                        uu___438
                                                        Prims.nat
                                                        (Pulse.Lib.PCM.Fraction.fractional
                                                         uu___438
                                                         (FStar.Pervasives.Native.option
                                                          uu___438
                                                          @x0))))
                                                      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (Valid
                                                       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                           uu___438)
                                                          (Pulse.Lib.PCM.Map.map
                                                           uu___438
                                                           Prims.nat
                                                           (Pulse.Lib.PCM.Fraction.fractional
                                                            uu___438
                                                            (FStar.Pervasives.Native.option
                                                             uu___438
                                                             @x0))))
                                                         (Pulse.Lib.GhostFractionalTable.a_map
                                                          uu___438
                                                          @x0))
                                                        @x16))
                                                      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (Valid
                                                       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (FStar.PCM.compatible
                                                        uu___438
                                                        (Pulse.Lib.PCM.Map.map
                                                         uu___438
                                                         Prims.nat
                                                         (Pulse.Lib.PCM.Fraction.fractional
                                                          uu___438
                                                          (FStar.Pervasives.Native.option
                                                           uu___438
                                                           @x0)))
                                                        (Pulse.Lib.GhostFractionalTable.a_map
                                                         uu___438
                                                         @x0)
                                                        (Pulse.Lib.GhostFractionalTable.singleton
                                                         uu___438
                                                         @x0
                                                         @x1
                                                         (Pulse.Lib.GhostFractionalTable.full_perm
                                                          Dummy_value)
                                                         @x2)
                                                        @x16)))
                                                     ;; def=FStar.PCM.fst(155,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                     (and
                                                      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (or
                                                       label_16
                                                       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                            uu___438)
                                                           (Pulse.Lib.PCM.Map.map
                                                            uu___438
                                                            Prims.nat
                                                            (Pulse.Lib.PCM.Fraction.fractional
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0))))
                                                          (Pulse.Lib.PCM.Map.pointwise
                                                           uu___438
                                                           (Pulse.Lib.PCM.Fraction.fractional
                                                            uu___438
                                                            (FStar.Pervasives.Native.option
                                                             uu___438
                                                             @x0))
                                                           Prims.nat
                                                           (Pulse.Lib.PCM.Fraction.pcm_frac
                                                            uu___438
                                                            (FStar.Pervasives.Native.option
                                                             uu___438
                                                             @x0))))
                                                         @x16)))
                                                      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (or
                                                       label_17
                                                       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                        (FStar.PCM.compatible
                                                         uu___438
                                                         (Pulse.Lib.PCM.Map.map
                                                          uu___438
                                                          Prims.nat
                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)))
                                                         (Pulse.Lib.PCM.Map.pointwise
                                                          uu___438
                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0))
                                                          Prims.nat
                                                          (Pulse.Lib.PCM.Fraction.pcm_frac
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)))
                                                         (Pulse.Lib.GhostFractionalTable.singleton
                                                          uu___438
                                                          @x0
                                                          @x1
                                                          (Pulse.Lib.GhostFractionalTable.full_perm
                                                           Dummy_value)
                                                          @x2)
                                                         @x16)))))
                                                    :qid @query.32))
                                                  ;; def=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                  (forall ((@x16 Term) (@x17 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x16
                                                       (Tm_refine_84958873bf87c4a0028e75348b437d63
                                                        uu___438
                                                        @x0
                                                        @x1
                                                        @x2))
                                                      (HasType
                                                       @x17
                                                       (Pulse.Lib.PCM.Map.map
                                                        uu___438
                                                        Prims.nat
                                                        (Pulse.Lib.PCM.Fraction.fractional
                                                         uu___438
                                                         (FStar.Pervasives.Native.option
                                                          uu___438
                                                          @x0))))
                                                      ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (Valid
                                                       ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                           uu___438)
                                                          (Pulse.Lib.PCM.Map.map
                                                           uu___438
                                                           Prims.nat
                                                           (Pulse.Lib.PCM.Fraction.fractional
                                                            uu___438
                                                            (FStar.Pervasives.Native.option
                                                             uu___438
                                                             @x0))))
                                                         (Pulse.Lib.PCM.Map.pointwise
                                                          uu___438
                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0))
                                                          Prims.nat
                                                          (Pulse.Lib.PCM.Fraction.pcm_frac
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0))))
                                                        @x17))
                                                      ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (Valid
                                                       ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (FStar.PCM.compatible
                                                        uu___438
                                                        (Pulse.Lib.PCM.Map.map
                                                         uu___438
                                                         Prims.nat
                                                         (Pulse.Lib.PCM.Fraction.fractional
                                                          uu___438
                                                          (FStar.Pervasives.Native.option
                                                           uu___438
                                                           @x0)))
                                                        (Pulse.Lib.PCM.Map.pointwise
                                                         uu___438
                                                         (Pulse.Lib.PCM.Fraction.fractional
                                                          uu___438
                                                          (FStar.Pervasives.Native.option
                                                           uu___438
                                                           @x0))
                                                         Prims.nat
                                                         (Pulse.Lib.PCM.Fraction.pcm_frac
                                                          uu___438
                                                          (FStar.Pervasives.Native.option
                                                           uu___438
                                                           @x0)))
                                                        (FStar.Map.upd
                                                         uu___438
                                                         Prims.nat
                                                         (Pulse.Lib.PCM.Fraction.fractional
                                                          uu___438
                                                          (FStar.Pervasives.Native.option
                                                           uu___438
                                                           @x0))
                                                         (Pulse.Lib.GhostFractionalTable.singleton
                                                          uu___438
                                                          @x0
                                                          @x1
                                                          (Pulse.Lib.GhostFractionalTable.full_perm
                                                           Dummy_value)
                                                          @x2)
                                                         @x1
                                                         (FStar.Pervasives.Native.Some
                                                          uu___438
                                                          (FStar.Pervasives.Native.tuple2
                                                           uu___438
                                                           U_zero
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)
                                                           PulseCore.FractionalPermission.perm)
                                                          (FStar.Pervasives.Native.Mktuple2
                                                           uu___438
                                                           U_zero
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)
                                                           PulseCore.FractionalPermission.perm
                                                           @x3
                                                           (BoxReal 1.0))))
                                                        @x17))
                                                      ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (forall ((@x18 Term))
                                                       (! (implies
                                                         (HasType
                                                          @x18
                                                          (Tm_refine_d51814ae2528848a2c22a6e5c49d1fb9
                                                           uu___438
                                                           @x0
                                                           @x1
                                                           @x2))
                                                         ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                         (and
                                                          ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                          (Valid
                                                           ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (FStar.PCM.composable
                                                            uu___438
                                                            (Pulse.Lib.PCM.Map.map
                                                             uu___438
                                                             Prims.nat
                                                             (Pulse.Lib.PCM.Fraction.fractional
                                                              uu___438
                                                              (FStar.Pervasives.Native.option
                                                               uu___438
                                                               @x0)))
                                                            (Pulse.Lib.PCM.Map.pointwise
                                                             uu___438
                                                             (Pulse.Lib.PCM.Fraction.fractional
                                                              uu___438
                                                              (FStar.Pervasives.Native.option
                                                               uu___438
                                                               @x0))
                                                             Prims.nat
                                                             (Pulse.Lib.PCM.Fraction.pcm_frac
                                                              uu___438
                                                              (FStar.Pervasives.Native.option
                                                               uu___438
                                                               @x0)))
                                                            (FStar.Map.upd
                                                             uu___438
                                                             Prims.nat
                                                             (Pulse.Lib.PCM.Fraction.fractional
                                                              uu___438
                                                              (FStar.Pervasives.Native.option
                                                               uu___438
                                                               @x0))
                                                             (Pulse.Lib.GhostFractionalTable.singleton
                                                              uu___438
                                                              @x0
                                                              @x1
                                                              (Pulse.Lib.GhostFractionalTable.full_perm
                                                               Dummy_value)
                                                              @x2)
                                                             @x1
                                                             (FStar.Pervasives.Native.Some
                                                              uu___438
                                                              (FStar.Pervasives.Native.tuple2
                                                               uu___438
                                                               U_zero
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)
                                                               PulseCore.FractionalPermission.perm)
                                                              (FStar.Pervasives.Native.Mktuple2
                                                               uu___438
                                                               U_zero
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)
                                                               PulseCore.FractionalPermission.perm
                                                               @x3
                                                               (BoxReal 1.0))))
                                                            @x18))
                                                          ;; def=FStar.PCM.fst(163,7-163,52); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                          (implies
                                                           ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (=
                                                            (FStar.PCM.op
                                                             uu___438
                                                             (Pulse.Lib.PCM.Map.map
                                                              uu___438
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (Pulse.Lib.PCM.Map.pointwise
                                                              uu___438
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0))
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.pcm_frac
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (Pulse.Lib.GhostFractionalTable.singleton
                                                              uu___438
                                                              @x0
                                                              @x1
                                                              (Pulse.Lib.GhostFractionalTable.full_perm
                                                               Dummy_value)
                                                              @x2)
                                                             @x18)
                                                            @x16)
                                                           ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (=
                                                            (FStar.PCM.op
                                                             uu___438
                                                             (Pulse.Lib.PCM.Map.map
                                                              uu___438
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (Pulse.Lib.PCM.Map.pointwise
                                                              uu___438
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0))
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.pcm_frac
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (FStar.Map.upd
                                                              uu___438
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0))
                                                              (Pulse.Lib.GhostFractionalTable.singleton
                                                               uu___438
                                                               @x0
                                                               @x1
                                                               (Pulse.Lib.GhostFractionalTable.full_perm
                                                                Dummy_value)
                                                               @x2)
                                                              @x1
                                                              (FStar.Pervasives.Native.Some
                                                               uu___438
                                                               (FStar.Pervasives.Native.tuple2
                                                                uu___438
                                                                U_zero
                                                                (FStar.Pervasives.Native.option
                                                                 uu___438
                                                                 @x0)
                                                                PulseCore.FractionalPermission.perm)
                                                               (FStar.Pervasives.Native.Mktuple2
                                                                uu___438
                                                                U_zero
                                                                (FStar.Pervasives.Native.option
                                                                 uu___438
                                                                 @x0)
                                                                PulseCore.FractionalPermission.perm
                                                                @x3
                                                                (BoxReal 1.0))))
                                                             @x18)
                                                            @x17))))
                                                        :pattern
                                                         ((FStar.PCM.composable
                                                           uu___438
                                                           (Pulse.Lib.PCM.Map.map
                                                            uu___438
                                                            Prims.nat
                                                            (Pulse.Lib.PCM.Fraction.fractional
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0)))
                                                           (Pulse.Lib.PCM.Map.pointwise
                                                            uu___438
                                                            (Pulse.Lib.PCM.Fraction.fractional
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0))
                                                            Prims.nat
                                                            (Pulse.Lib.PCM.Fraction.pcm_frac
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0)))
                                                           (Pulse.Lib.GhostFractionalTable.singleton
                                                            uu___438
                                                            @x0
                                                            @x1
                                                            (Pulse.Lib.GhostFractionalTable.full_perm
                                                             Dummy_value)
                                                            @x2)
                                                           @x18))
                                                        :qid @query.34)))
                                                     ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                     (and
                                                      ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (or
                                                       label_18
                                                       ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                            uu___438)
                                                           (Pulse.Lib.PCM.Map.map
                                                            uu___438
                                                            Prims.nat
                                                            (Pulse.Lib.PCM.Fraction.fractional
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0))))
                                                          (Pulse.Lib.GhostFractionalTable.a_map
                                                           uu___438
                                                           @x0))
                                                         @x17)))
                                                      ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (or
                                                       label_19
                                                       ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                        (FStar.PCM.compatible
                                                         uu___438
                                                         (Pulse.Lib.PCM.Map.map
                                                          uu___438
                                                          Prims.nat
                                                          (Pulse.Lib.PCM.Fraction.fractional
                                                           uu___438
                                                           (FStar.Pervasives.Native.option
                                                            uu___438
                                                            @x0)))
                                                         (Pulse.Lib.GhostFractionalTable.a_map
                                                          uu___438
                                                          @x0)
                                                         (Pulse.Lib.GhostFractionalTable.singleton
                                                          uu___438
                                                          @x0
                                                          @x1
                                                          (Pulse.Lib.GhostFractionalTable.full_perm
                                                           Dummy_value)
                                                          @x3)
                                                         @x17)))
                                                      ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                      (forall ((@x18 Term))
                                                       (! (implies
                                                         (HasType
                                                          @x18
                                                          (Tm_refine_6eef840a10c3ce87e5983a4b00ef1e16
                                                           uu___438
                                                           @x0
                                                           @x1
                                                           @x2))
                                                         ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                         (and
                                                          ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                          (or
                                                           label_20
                                                           ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                            (FStar.PCM.composable
                                                             uu___438
                                                             (Pulse.Lib.PCM.Map.map
                                                              uu___438
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (Pulse.Lib.GhostFractionalTable.a_map
                                                              uu___438
                                                              @x0)
                                                             (Pulse.Lib.GhostFractionalTable.singleton
                                                              uu___438
                                                              @x0
                                                              @x1
                                                              (Pulse.Lib.GhostFractionalTable.full_perm
                                                               Dummy_value)
                                                              @x3)
                                                             @x18)))
                                                          (implies
                                                           ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (=
                                                            (FStar.PCM.op
                                                             uu___438
                                                             (Pulse.Lib.PCM.Map.map
                                                              uu___438
                                                              Prims.nat
                                                              (Pulse.Lib.PCM.Fraction.fractional
                                                               uu___438
                                                               (FStar.Pervasives.Native.option
                                                                uu___438
                                                                @x0)))
                                                             (Pulse.Lib.GhostFractionalTable.a_map
                                                              uu___438
                                                              @x0)
                                                             (Pulse.Lib.GhostFractionalTable.singleton
                                                              uu___438
                                                              @x0
                                                              @x1
                                                              (Pulse.Lib.GhostFractionalTable.full_perm
                                                               Dummy_value)
                                                              @x2)
                                                             @x18)
                                                            @x16)
                                                           ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                           (or
                                                            label_21
                                                            ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.GhostFractionalTable.fst(68,2-68,4)
                                                            (=
                                                             (FStar.PCM.op
                                                              uu___438
                                                              (Pulse.Lib.PCM.Map.map
                                                               uu___438
                                                               Prims.nat
                                                               (Pulse.Lib.PCM.Fraction.fractional
                                                                uu___438
                                                                (FStar.Pervasives.Native.option
                                                                 uu___438
                                                                 @x0)))
                                                              (Pulse.Lib.GhostFractionalTable.a_map
                                                               uu___438
                                                               @x0)
                                                              (Pulse.Lib.GhostFractionalTable.singleton
                                                               uu___438
                                                               @x0
                                                               @x1
                                                               (Pulse.Lib.GhostFractionalTable.full_perm
                                                                Dummy_value)
                                                               @x3)
                                                              @x18)
                                                             @x17)))))
                                                        :pattern
                                                         ((FStar.PCM.composable
                                                           uu___438
                                                           (Pulse.Lib.PCM.Map.map
                                                            uu___438
                                                            Prims.nat
                                                            (Pulse.Lib.PCM.Fraction.fractional
                                                             uu___438
                                                             (FStar.Pervasives.Native.option
                                                              uu___438
                                                              @x0)))
                                                           (Pulse.Lib.GhostFractionalTable.a_map
                                                            uu___438
                                                            @x0)
                                                           (Pulse.Lib.GhostFractionalTable.singleton
                                                            uu___438
                                                            @x0
                                                            @x1
                                                            (Pulse.Lib.GhostFractionalTable.full_perm
                                                             Dummy_value)
                                                            @x2)
                                                           @x18))
                                                        :qid @query.35))))
                                                    :qid @query.33))))
                                                :qid @query.31))))
                                            :qid @query.30)))
                                         :qid @query.29)))
                                      :qid @query.28))))
                                  :qid @query.27))))
                              :qid @query.26)))
                           :qid @query.25))))
                       :qid @query.24)))
                    :qid @query.23)))
                 :qid @query.22))))
             :qid @query.21))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.fp_upd_singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.PCM.Fraction.perm_ok (Term) Term)
; Equation for Pulse.Lib.PCM.Fraction.perm_ok
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.perm_ok; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(63,4-63,11); use=Pulse.Lib.PCM.Fraction.fst(63,4-63,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.PCM.Fraction.perm_ok @x0) (FStar.Real.op_Less_Equals_Dot @x0 (BoxReal 1.0)))
    :pattern ((Pulse.Lib.PCM.Fraction.perm_ok @x0))
    :qid equation_Pulse.Lib.PCM.Fraction.perm_ok))
  :named equation_Pulse.Lib.PCM.Fraction.perm_ok))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.perm_ok; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(63,4-63,11); use=Pulse.Lib.PCM.Fraction.fst(63,4-63,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Real.real)
     (HasType (Pulse.Lib.PCM.Fraction.perm_ok @x0) Prims.prop))
    :pattern ((Pulse.Lib.PCM.Fraction.perm_ok @x0))
    :qid typing_Pulse.Lib.PCM.Fraction.perm_ok))
  :named typing_Pulse.Lib.PCM.Fraction.perm_ok))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (old: a)
;   (p: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok Pulse.Lib.GhostFractionalTable.full_perm)).
;   Prims.hasEq Prims.nat
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(78,2-78,11): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(78,2-78,58): st
; @Pulse.Lib.GhostFractionalTable.fst(78,2-78,58): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(77,2-77,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(77,2-77,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(77,2-79,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.update] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.PCM.Fraction.perm_ok (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)))))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.update, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (old: a)
;   (p: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok Pulse.Lib.GhostFractionalTable.full_perm))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok Pulse.Lib.GhostFractionalTable.full_perm
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(79,2-79,13): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(79,2-79,13): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(78,2-79,14): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(77,2-77,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(77,2-77,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(77,2-79,14): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.update] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType
        @x5
        (Prims.squash
         (Pulse.Lib.PCM.Fraction.perm_ok (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value))))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(79,7-79,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-79,13)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(79,7-79,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-79,13)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(79,7-79,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-79,13)
        (Pulse.Lib.PCM.Fraction.perm_ok (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.update, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0). Prims.hasEq Prims.nat
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.take_i] (...)’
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
      (HasType @x0 (Tm_type U_zero))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.take_i, 1)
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.GhostFractionalTable.a_map a))
;   (n: Prims.nat)
;   (__: Prims.unit).
;   n + 1 >= 0
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(87,2-88,12): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostFractionalTable.fst(90,2-95,69): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.take_i] (...)’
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
       (HasType
        @x1
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)))
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.unit))
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.take_i, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.GhostFractionalTable.a_map a))
;   (n: Prims.nat).
;   n + 1 >= 0 /\
;   FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;     (Pulse.Lib.GhostFractionalTable.full_table_above (n + 1))
;     (Pulse.Lib.GhostFractionalTable.singleton n
;         Pulse.Lib.GhostFractionalTable.full_perm
;         FStar.Pervasives.Native.None)
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(90,9-94,3): core_check_term
; @Pulse.Lib.GhostFractionalTable.fst(90,2-94,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(90,2-94,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(90,2-95,69): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.take_i] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType
        @x1
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)))
       (HasType @x2 Prims.nat))
      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(93,43-93,45)
      (and
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
        (>= (BoxInt_proj_0 (Prims.op_Addition @x2 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(93,43-93,45)
       (or
        label_2
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(93,43-93,45)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(93,43-93,45)
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.full_table_above
           U_zero
           @x0
           (Prims.op_Addition @x2 (BoxInt 1)))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
           (FStar.Pervasives.Native.None U_zero @x0)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.take_i, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.GhostFractionalTable.a_map a))
;   (n: Prims.nat)
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.full_table_above n)
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.full_table_above (n + 1))
;             (Pulse.Lib.GhostFractionalTable.singleton n
;                 Pulse.Lib.GhostFractionalTable.full_perm
;                 FStar.Pervasives.Native.None)))).
;   Pulse.Lib.GhostPCMReference.pts_to r (Pulse.Lib.GhostFractionalTable.full_table_above n) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.full_table_above (n + 1))
;         (Pulse.Lib.GhostFractionalTable.singleton n
;             Pulse.Lib.GhostFractionalTable.full_perm
;             FStar.Pervasives.Native.None))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.take_i] (...)’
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
       (HasType
        @x1
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)))
       (HasType @x2 Prims.nat)
       (HasType
        @x3
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.full_table_above U_zero @x0 @x2)
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.full_table_above
            U_zero
            @x0
            (Prims.op_Addition @x2 (BoxInt 1)))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
            (FStar.Pervasives.Native.None U_zero @x0)))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-95,63); use=Pulse.Lib.GhostFractionalTable.fst(7,53-95,68)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-95,63); use=Pulse.Lib.GhostFractionalTable.fst(7,53-95,68)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         @x1
         (Pulse.Lib.GhostFractionalTable.full_table_above U_zero @x0 @x2))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         @x1
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.full_table_above
           U_zero
           @x0
           (Prims.op_Addition @x2 (BoxInt 1)))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
           (FStar.Pervasives.Native.None U_zero @x0)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.take_i, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.GhostFractionalTable.a_map a))
;   (n: Prims.nat).
;   FStar.Map.equal (Pulse.Lib.GhostFractionalTable.full_table_above n)
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.full_table_above (n + 1))
;         (Pulse.Lib.GhostFractionalTable.singleton n
;             Pulse.Lib.GhostFractionalTable.full_perm
;             FStar.Pervasives.Native.None))
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(90,2-94,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(90,2-94,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(90,2-95,69): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.take_i] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType
        @x1
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)))
       (HasType @x2 Prims.nat))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-93,68); use=Pulse.Lib.GhostFractionalTable.fst(7,53-93,83)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-93,68); use=Pulse.Lib.GhostFractionalTable.fst(7,53-93,83)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-93,68); use=Pulse.Lib.GhostFractionalTable.fst(7,53-93,83)
        (FStar.Map.equal
         U_zero
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
         (Pulse.Lib.GhostFractionalTable.full_table_above U_zero @x0 @x2)
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.full_table_above
           U_zero
           @x0
           (Prims.op_Addition @x2 (BoxInt 1)))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)
           (FStar.Pervasives.Native.None U_zero @x0)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.take_i, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (p: a)
;   (i: Prims.nat)
;   (__: Prims.unit).
;   i + 1 >= 0
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fsti(34,4-35,10): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostFractionalTable.fsti(29,0-35,22): post_hint_typing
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 @x0)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.unit))
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t: Pulse.Lib.GhostFractionalTable.table a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (p: a).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (i: Prims.nat) (x: Prims.unit). (* - Could not prove post-condition *) i + 1 >= 0
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostFractionalTable.alloc’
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
   ;; def=Pulse.Lib.GhostFractionalTable.fsti(29,0-35,22); use=Pulse.Lib.GhostFractionalTable.fsti(29,0-35,22)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.GhostFractionalTable.fsti(30,10-35,10); use=Pulse.Lib.GhostFractionalTable.fsti(30,10-35,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
         ;; def=Pulse.Lib.GhostFractionalTable.fsti(30,15-35,10); use=Pulse.Lib.GhostFractionalTable.fsti(30,15-35,10)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 @x0)
            ;; def=Pulse.Lib.GhostFractionalTable.fsti(30,27-35,10); use=Pulse.Lib.GhostFractionalTable.fsti(30,27-35,10)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 Prims.nat) (HasType @x4 Prims.unit))
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.GhostFractionalTable.fsti(34,18-34,19)
               (or
                label_1
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.GhostFractionalTable.fsti(34,18-34,19)
                (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.alloc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (p: a)
;   (i: Prims.nat)
;   (__: Prims.unit).
;   i + 1 >= 0
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(104,2-105,8): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostFractionalTable.fst(107,2-111,16): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.alloc] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 @x0)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.unit))
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.alloc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (p: a)
;   (i: Prims.nat)
;   (__: Prims.unit).
;   Prims.hasEq Prims.nat
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(109,2-109,11): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(109,2-109,52): st
; @Pulse.Lib.GhostFractionalTable.fst(109,2-109,52): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(107,2-111,16): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.alloc] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 @x0)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.unit))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.alloc, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (p: a)
;   (i: Prims.nat)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   i + 1 >= 0
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fsti(9,29-9,56): core_check_term
; check_slprop_with_core
; @Pulse.Lib.GhostFractionalTable.fst(111,2-111,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(111,2-111,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(110,2-110,13): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(110,2-110,13): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(107,2-111,16): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.alloc] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 @x0)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit))
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x3 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.alloc, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (p: a)
;   (i: Prims.nat)
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok Pulse.Lib.GhostFractionalTable.full_perm
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(110,2-110,13): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(110,2-110,13): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(109,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(108,2-111,16): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(107,2-107,17): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(107,2-111,16): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.alloc] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 @x0)
       (HasType @x3 Prims.nat)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(110,7-110,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-110,13)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(110,7-110,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-110,13)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(110,7-110,13); use=Pulse.Lib.GhostFractionalTable.fst(43,11-110,13)
        (Pulse.Lib.PCM.Fraction.perm_ok (Pulse.Lib.GhostFractionalTable.full_perm Dummy_value)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.alloc, 5)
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named refinement_kinding_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x3))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (Prims.op_GreaterThanOrEqual @x2 @x3) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named refinement_interpretation_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; haseq for Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1))))
    :qid haseqTm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named haseqTm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (n: Prims.nat)
;   (_if_hyp: Prims.squash (i >= n == true))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f)).
;   Prims.hasEq Prims.nat
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(125,4-125,14): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(125,4-125,20): st
; @Pulse.Lib.GhostFractionalTable.fst(125,4-125,20): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(124,4-124,17): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(124,4-124,17): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_if
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_If
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.in_bounds] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 Prims.nat)
       (HasType @x6 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x5))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.in_bounds, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named refinement_kinding_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x3))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (Prims.op_GreaterThanOrEqual @x2 @x3) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named refinement_interpretation_Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; haseq for Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x0 @x1))))
    :qid haseqTm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
  :named haseqTm_refine_e545e98d5e6c97a926b0d8f0e356a3ec))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (n: Prims.nat)
;   (_if_hyp: Prims.squash (i >= n == true))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.full_table_above n)
;         (Pulse.Lib.GhostFractionalTable.singleton i f (FStar.Pervasives.Native.Some p)))).
;   Prims.l_False
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(126,4-126,17): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(126,4-126,17): st
; @Pulse.Lib.GhostFractionalTable.fst(126,4-126,17): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(126,4-126,17): Tm_Return
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(125,4-126,17): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(124,4-124,17): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(124,4-124,17): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_if
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_If
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.in_bounds] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 Prims.nat)
       (HasType @x6 (Tm_refine_e545e98d5e6c97a926b0d8f0e356a3ec @x2 @x5))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.full_table_above U_zero @x0 @x5)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x4))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.in_bounds, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named refinement_kinding_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x3))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (Prims.op_GreaterThanOrEqual @x2 @x3) (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named refinement_interpretation_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; haseq for Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1))))
    :qid haseqTm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named haseqTm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (n: Prims.nat)
;   (_if_hyp: Prims.squash (i >= n == false)).
;   i < n
; Context: While encoding a query
; @dummy(0,0-0,0): check_return
; @dummy(0,0-0,0): Tm_Return
; @dummy(0,0-0,0): check_assert
; @dummy(0,0-0,0): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_if
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_If
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.in_bounds] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 Prims.nat)
       (HasType @x6 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x5)))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48); use=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48); use=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x5))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.in_bounds, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named refinement_kinding_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x3))
     (and (HasTypeFuel @u0 @x1 Prims.unit) (= (Prims.op_GreaterThanOrEqual @x2 @x3) (BoxBool false))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named refinement_interpretation_Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; haseq for Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x0 @x1))))
    :qid haseqTm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
  :named haseqTm_refine_bc50a9e87694aa6e44bc859ff33a0ea2))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (n: Prims.nat)
;   (_if_hyp: Prims.squash (i >= n == false))
;   (_if_br: Prims.unit)
;   (__: Prims.squash (i < n)).
;   i < n
; Context: While encoding a query
; @dummy(0,0-0,0): check_return
; @dummy(0,0-0,0): Tm_Return
; @dummy(0,0-0,0): check_assert
; @dummy(0,0-0,0): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(123,4-123,19): check_if
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_If
; @Pulse.Lib.GhostFractionalTable.fst(121,2-127,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.in_bounds] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 Prims.nat)
       (HasType @x6 (Tm_refine_bc50a9e87694aa6e44bc859ff33a0ea2 @x2 @x5))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Prims.squash (Prims.b2t (Prims.op_LessThan @x2 @x5)))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48); use=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48); use=Pulse.Lib.GhostFractionalTable.fst(119,43-119,48)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x5))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.in_bounds, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a).
;   f0 +. f1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fsti(47,4-47,43): check_term_with_expected_type_and_effect
; check_slprop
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t: Pulse.Lib.GhostFractionalTable.table a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (i: Prims.nat).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (f0: PulseCore.FractionalPermission.perm).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (f1: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (f: PulseCore.FractionalPermission.perm).
;             (* - Subtyping check failed\n  - Expected type Type got type Type *)
;             forall (p: a).
;               (* - Subtyping check failed\n  - Expected type PulseCore.FractionalPermission.perm got type FStar.Real.real *)
;               f0 +. f1 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostFractionalTable.share’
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
   ;; def=Pulse.Lib.GhostFractionalTable.fsti(44,0-49,40); use=Pulse.Lib.GhostFractionalTable.fsti(44,0-49,40)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,10-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,10-49,30)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
         ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,15-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,15-49,30)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.nat)
            ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 PulseCore.FractionalPermission.perm)
               ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,33-49,30)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 PulseCore.FractionalPermission.perm)
                     ;; def=Pulse.Lib.GhostFractionalTable.fsti(45,43-49,30); use=Pulse.Lib.GhostFractionalTable.fsti(45,43-49,30)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType @x6 @x0)
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(47,37-47,39)
                        (or
                         label_1
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(47,37-47,39)
                         (Valid
                          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(47,37-47,39)
                          (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a).
;   f0 +. f1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(134,2-134,41): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (__: Prims.squash (f == f0 +. f1))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f)).
;   Prims.hasEq Prims.nat /\
;   FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;     (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;     (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p))
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(139,9-143,3): core_check_term
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-146,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x5 @x3 @x4))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5))))
      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(142,42-142,44)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(142,42-142,44)
       (or
        label_2
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(142,42-142,44)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(142,42-142,44)
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm) (p: a) (__: Prims.squash (f == f0 +. f1))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p))))).
;   Pulse.Lib.GhostPCMReference.pts_to t
;     (Pulse.Lib.GhostFractionalTable.singleton i f (FStar.Pervasives.Native.Some p)) ==
;   Pulse.Lib.GhostPCMReference.pts_to t
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p)))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x5 @x3 @x4))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x9
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-144,63); use=Pulse.Lib.GhostFractionalTable.fst(7,53-144,63)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-144,63); use=Pulse.Lib.GhostFractionalTable.fst(7,53-144,63)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         (FStar.Ghost.reveal U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0) @x1)
         (Pulse.Lib.GhostFractionalTable.singleton
          U_zero
          @x0
          @x2
          @x5
          (FStar.Pervasives.Native.Some U_zero @x0 @x6)))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         (FStar.Ghost.reveal U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0) @x1)
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm) (p: a) (__: Prims.squash (f == f0 +. f1))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p)))))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok f1
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(146,2-146,25): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(146,2-146,25): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(145,2-145,25): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(145,2-145,25): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-146,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x5 @x3 @x4))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x9
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))))))
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(146,20-146,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-146,22)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(146,20-146,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-146,22)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(146,20-146,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-146,22)
        (Pulse.Lib.PCM.Fraction.perm_ok @x4))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm) (p: a) (__: Prims.squash (f == f0 +. f1))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p)))))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok f0
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(145,2-145,25): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(145,2-145,25): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(144,2-146,25): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-146,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x5 @x3 @x4))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x9
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))))))
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(145,20-145,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-145,22)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(145,20-145,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-145,22)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(145,20-145,22); use=Pulse.Lib.GhostFractionalTable.fst(43,11-145,22)
        (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40); use=Pulse.Lib.GhostFractionalTable.fst(134,27-134,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (__: Prims.squash (f == f0 +. f1))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f)).
;   FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;         (f0 +. f1)
;         (FStar.Pervasives.Native.Some p))
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some p)))
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(139,2-143,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(138,2-138,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(138,2-146,25): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 @x0)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x5 @x3 @x4))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-142,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-142,78)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-142,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-142,78)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-142,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-142,78)
        (FStar.Map.equal
         U_zero
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
         (Pulse.Lib.GhostFractionalTable.singleton
          U_zero
          @x0
          @x2
          (FStar.Real.op_Plus_Dot @x3 @x4)
          (FStar.Pervasives.Native.Some U_zero @x0 @x6))
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.share, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (q: a)
;   (__: Prims.unit).
;   f0 +. f1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fsti(56,4-56,45): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostFractionalTable.fsti(51,0-56,45): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.0, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t: Pulse.Lib.GhostFractionalTable.table a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (i: Prims.nat).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (f0: PulseCore.FractionalPermission.perm).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (f1: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (p: a).
;             (* - Subtyping check failed\n  - Expected type Type got type Type *)
;             forall (q: a) (x: Prims.unit). (* - Could not prove post-condition *) f0 +. f1 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostFractionalTable.gather’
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
   ;; def=Pulse.Lib.GhostFractionalTable.fsti(51,0-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(51,0-56,45)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,11-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,11-56,45)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
         ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,16-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,16-56,45)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.nat)
            ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,28-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,28-56,45)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 PulseCore.FractionalPermission.perm)
               ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,42-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,42-56,45)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,42-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,42-56,45)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 @x0)
                     ;; def=Pulse.Lib.GhostFractionalTable.fsti(52,56-56,45); use=Pulse.Lib.GhostFractionalTable.fsti(52,56-56,45)
                     (forall ((@x6 Term) (@x7 Term))
                      (! (implies
                        (and (HasType @x6 @x0) (HasType @x7 Prims.unit))
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(56,20-56,22)
                        (or
                         label_1
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(56,20-56,22)
                         (Valid
                          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostFractionalTable.fsti(56,20-56,22)
                          (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (q: a)
;   (__: Prims.unit).
;   f0 +. f1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(154,3-154,44): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0)
;   (t: Pulse.Lib.GhostFractionalTable.table a)
;   (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm)
;   (f1: PulseCore.FractionalPermission.perm)
;   (p: a)
;   (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1)).
;   Prims.hasEq Prims.nat
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(158,2-158,12): core_check_term_at_type
; @Pulse.Lib.GhostFractionalTable.fst(158,2-158,66): st
; @Pulse.Lib.GhostFractionalTable.fst(158,2-158,66): Tm_ST
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4))))
      ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Prims.fst(90,23-90,30)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q)))).
;   f0 +. f1 >. 0.0R /\
;   FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;     (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;     (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(159,9-163,3): core_check_term
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))))))
      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(162,42-162,44)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 0.0))))
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(162,42-162,44)
       (or
        label_2
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(162,42-162,44)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostFractionalTable.fst(162,42-162,44)
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))).
;   p == q
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): check_return
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): Tm_Return
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))
       (HasType
        @x10
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x5))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43); use=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43); use=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43)
       (= @x5 @x6)))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q)))))
;   (__: Prims.unit) (__: Prims.squash (p == q)).
;   p == q
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): check_return
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): Tm_Return
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))
       (HasType
        @x10
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x5))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6))))))
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x6)))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43); use=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43); use=Pulse.Lib.GhostFractionalTable.fst(150,56-154,43)
       (= @x5 @x6)))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))).
;   Pulse.Lib.PCM.Fraction.perm_ok (f0 +. f1)
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(164,2-164,33): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))
       (HasType
        @x10
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x5))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(164,21-164,29); use=Pulse.Lib.GhostFractionalTable.fst(43,11-164,29)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(164,21-164,29); use=Pulse.Lib.GhostFractionalTable.fst(43,11-164,29)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(164,21-164,29); use=Pulse.Lib.GhostFractionalTable.fst(43,11-164,29)
        (Pulse.Lib.PCM.Fraction.perm_ok (FStar.Real.op_Plus_Dot @x3 @x4)))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))
;   (__:
;   Prims.squash (FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;             (f0 +. f1)
;             (FStar.Pervasives.Native.Some p))
;         (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;             (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;             (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))))).
;   Pulse.Lib.GhostPCMReference.pts_to t
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q))) ==
;   Pulse.Lib.GhostPCMReference.pts_to t
;     (Pulse.Lib.GhostFractionalTable.singleton i (f0 +. f1) (FStar.Pervasives.Native.Some p))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))
       (HasType
        @x10
        (Prims.squash
         (FStar.Map.equal
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           (FStar.Real.op_Plus_Dot @x3 @x4)
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.Map.map
            U_zero
            Prims.nat
            (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
           (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x3
            (FStar.Pervasives.Native.Some U_zero @x0 @x5))
           (Pulse.Lib.GhostFractionalTable.singleton
            U_zero
            @x0
            @x2
            @x4
            (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-164,32); use=Pulse.Lib.GhostFractionalTable.fst(7,53-164,32)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-164,32); use=Pulse.Lib.GhostFractionalTable.fst(7,53-164,32)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         (FStar.Ghost.reveal U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0) @x1)
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.Map.map
          U_zero
          Prims.nat
          (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
         (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
         (FStar.Ghost.reveal U_zero (Pulse.Lib.GhostFractionalTable.tab U_zero @x0) @x1)
         (Pulse.Lib.GhostFractionalTable.singleton
          U_zero
          @x0
          @x2
          (FStar.Real.op_Plus_Dot @x3 @x4)
          (FStar.Pervasives.Native.Some U_zero @x0 @x5))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type0) (t: Pulse.Lib.GhostFractionalTable.table a) (i: Prims.nat)
;   (f0: PulseCore.FractionalPermission.perm) (f1: PulseCore.FractionalPermission.perm) (p: a) (q: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok f1))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q)))).
;   FStar.Map.equal (Pulse.Lib.GhostFractionalTable.singleton i
;         (f0 +. f1)
;         (FStar.Pervasives.Native.Some p))
;     (FStar.PCM.op (Pulse.Lib.GhostFractionalTable.a_map a)
;         (Pulse.Lib.GhostFractionalTable.singleton i f0 (FStar.Pervasives.Native.Some p))
;         (Pulse.Lib.GhostFractionalTable.singleton i f1 (FStar.Pervasives.Native.Some q)))
; Context: While encoding a query
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(159,2-163,3): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): check_bind
; @Pulse.Lib.GhostFractionalTable.fst(158,2-164,34): Tm_Bind
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(157,2-157,15): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): check_assert
; @Pulse.Lib.GhostFractionalTable.fst(156,2-156,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostFractionalTable.fst(156,2-164,34): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostFractionalTable.gather] (...)’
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
       (HasType @x1 (Pulse.Lib.GhostFractionalTable.table @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 @x0)
       (HasType @x6 @x0)
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x8 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType
        @x9
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6))))))
      ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-162,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-162,78)
      (or
       label_1
       ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-162,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-162,78)
       (Valid
        ;; def=Pulse.Lib.GhostFractionalTable.fst(7,4-162,78); use=Pulse.Lib.GhostFractionalTable.fst(7,53-162,78)
        (FStar.Map.equal
         U_zero
         Prims.nat
         (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0))
         (Pulse.Lib.GhostFractionalTable.singleton
          U_zero
          @x0
          @x2
          (FStar.Real.op_Plus_Dot @x3 @x4)
          (FStar.Pervasives.Native.Some U_zero @x0 @x5))
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.Map.map
           U_zero
           Prims.nat
           (Pulse.Lib.PCM.Fraction.fractional U_zero (FStar.Pervasives.Native.option U_zero @x0)))
          (Pulse.Lib.GhostFractionalTable.a_map U_zero @x0)
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x3
           (FStar.Pervasives.Native.Some U_zero @x0 @x5))
          (Pulse.Lib.GhostFractionalTable.singleton
           U_zero
           @x0
           @x2
           @x4
           (FStar.Pervasives.Native.Some U_zero @x0 @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostFractionalTable.gather, 9)
; STATUS: unsat
