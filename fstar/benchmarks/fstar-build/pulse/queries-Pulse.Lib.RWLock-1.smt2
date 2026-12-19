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
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq Prims.nat
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let index_set’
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
   ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
   (or
    label_1
    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
    (Valid
     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
     (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (Pulse.Lib.RWLock.index_set, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FiniteSet.Base.all_finite_set_facts (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.cardinality (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.choose (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.difference (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.difference_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.difference_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.difference_doesnt_include_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.disjoint (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.disjoint_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.empty_set_contains_no_elements_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.emptyset (Term) Term)
(declare-fun FStar.FiniteSet.Base.equal (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.equal_extensionality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.equal_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.insert_contains_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_member_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_nonmember_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.insert_remove_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.intersection_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_left_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.intersection_idempotent_right_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.length_zero_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.list_nonrepeating (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.FiniteSet.Base.mem (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.remove_insert_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.set (Term) Term)
(declare-fun FStar.FiniteSet.Base.set_as_list (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.set_as_list_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton (Term Term) Term)
(declare-fun FStar.FiniteSet.Base.singleton_cardinality_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton_contains_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.singleton_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.subset (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.subset_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union (Term Term Term) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_contains_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_idempotent_left_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_idempotent_right_fact (Dummy_sort) Term)
(declare-fun FStar.FiniteSet.Base.union_of_disjoint_fact (Dummy_sort) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Real.op_Greater_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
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
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.RWLock.frac () Term)
(declare-fun Pulse.Lib.RWLock.index_set () Term)
(declare-fun Tm_abs_002d73c928634d063f5655cba73a1565 () Term)
(declare-fun Tm_abs_0209af1c58be300a103c619a6669bbe8 () Term)
(declare-fun Tm_abs_04a78d7237469b3ebaf82f12e9536c35 (Term) Term)
(declare-fun Tm_abs_05821454cc07a24e57af36af72bac3a0 () Term)
(declare-fun Tm_abs_08bd0c776cec09af16e0aaa14997c49c (Term Term) Term)
(declare-fun Tm_abs_0f4a32ad9456ff91123b405452dfaa6a (Term Term) Term)
(declare-fun Tm_abs_113e3d8e818c62d675e1801f17dddd16 (Term Term) Term)
(declare-fun Tm_abs_11dd68a27de5bc7921b7688c62ed6181 (Term) Term)
(declare-fun Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c () Term)
(declare-fun Tm_abs_15c1e5bd936b90d419abb1ff370598f5 (Term) Term)
(declare-fun Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 (Term Term) Term)
(declare-fun Tm_abs_1c8efbf7de1b13da0242e727bba831be () Term)
(declare-fun Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 (Term) Term)
(declare-fun Tm_abs_1f02c590bfc80868a684ab72753df827 (Term Term) Term)
(declare-fun Tm_abs_1f3333750372e9eab192f269abe62a4f (Term Term) Term)
(declare-fun Tm_abs_2091cd7b7c77c6718795fcf336fb8285 (Term Term Term) Term)
(declare-fun Tm_abs_2226c2b9d8afa24bce571d7925345c66 () Term)
(declare-fun Tm_abs_2351f3e974c9368997c2f743f0392e92 (Term) Term)
(declare-fun Tm_abs_252b45a9bdba8de72410ffa8f147cf67 (Term) Term)
(declare-fun Tm_abs_25387e48948dfea511a0a1db4d011337 () Term)
(declare-fun Tm_abs_25c979e081dfd298722e301dba16738d (Term Term) Term)
(declare-fun Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 (Term Term) Term)
(declare-fun Tm_abs_28d632ee464d092f39c2ba3b603a633d (Term) Term)
(declare-fun Tm_abs_2a3837894fdc8929527d9eee51fb4d65 (Term) Term)
(declare-fun Tm_abs_2b732e474d0be9bfabae7af392d527b9 () Term)
(declare-fun Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a (Term Term) Term)
(declare-fun Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 () Term)
(declare-fun Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c (Term Term) Term)
(declare-fun Tm_abs_2eba9615592f895aba899d2c0417a9cf (Term) Term)
(declare-fun Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 (Term Term) Term)
(declare-fun Tm_abs_3180c18d90a3dfac8aad194c836b60f5 (Term) Term)
(declare-fun Tm_abs_35c28690bc18e850364e9a7409b15ae0 () Term)
(declare-fun Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead () Term)
(declare-fun Tm_abs_3e350befd8a9204a46e0b07217193a66 (Term Term Term) Term)
(declare-fun Tm_abs_44ceaa160d9591ed9fab79772911965c (Term) Term)
(declare-fun Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 (Term Term) Term)
(declare-fun Tm_abs_492f7f3e9210eaed43e5849e99b40522 (Term) Term)
(declare-fun Tm_abs_4b551b2766a7730315b1be7178d9e59b (Term Term) Term)
(declare-fun Tm_abs_4b9cb388d2197913b463b889e06d4be8 () Term)
(declare-fun Tm_abs_4d93c5440f8fcd2ec38993132df44093 (Term) Term)
(declare-fun Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe (Term) Term)
(declare-fun Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 (Term Term) Term)
(declare-fun Tm_abs_5d1cefd81357a483d4f58c635b575d75 (Term) Term)
(declare-fun Tm_abs_614899ea70c63f281968c3ef3775e082 () Term)
(declare-fun Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 (Term Term) Term)
(declare-fun Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 (Term) Term)
(declare-fun Tm_abs_6a8a5bdc854457badf1a968c870b7442 () Term)
(declare-fun Tm_abs_6af39219f8d68f92df1c9e7bdfadadef (Term) Term)
(declare-fun Tm_abs_6cb311574e99d6639e3074dc0669842a (Term Term Term) Term)
(declare-fun Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 (Term) Term)
(declare-fun Tm_abs_70eb6ffd8ecde383b5510ac772258112 (Term Term) Term)
(declare-fun Tm_abs_7496333d6afa32ad453db7953de61374 (Term Term Term) Term)
(declare-fun Tm_abs_75e468fe3e835ccbd205b7b44045c8fd () Term)
(declare-fun Tm_abs_7be25cd77e2f5cc119425762c06df74e (Term Term) Term)
(declare-fun Tm_abs_8c4f78e2e8773710c8a7500879581899 (Term Term Term) Term)
(declare-fun Tm_abs_925234d6412dafee6bac6b280228a3ed (Term) Term)
(declare-fun Tm_abs_956e72d74d1562cfe92f3dedd54f3369 (Term) Term)
(declare-fun Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b (Term) Term)
(declare-fun Tm_abs_981f9144dcd6c008c34607b9bc2180f1 (Term Term Term) Term)
(declare-fun Tm_abs_9854602d628163e48fe0132ebebd2d4c (Term Term) Term)
(declare-fun Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 () Term)
(declare-fun Tm_abs_995c6ef40612f845137b6adef9a5d429 (Term) Term)
(declare-fun Tm_abs_9a9925111eded2d594b8061e052188a0 () Term)
(declare-fun Tm_abs_9e103e1a1c7618d97cea7622fc181e64 () Term)
(declare-fun Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff () Term)
(declare-fun Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d (Term) Term)
(declare-fun Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da (Term Term Term) Term)
(declare-fun Tm_abs_a81688f3fa539788bea288c8cfb70a6c () Term)
(declare-fun Tm_abs_a8ceb1e4480f23925305c6501a006416 () Term)
(declare-fun Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 () Term)
(declare-fun Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a () Term)
(declare-fun Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d (Term) Term)
(declare-fun Tm_abs_ac13d37da711d6da5ba7669a11ea83dd (Term Term) Term)
(declare-fun Tm_abs_b0c50d6719d1f2428a13f588d8825914 () Term)
(declare-fun Tm_abs_b2acadf15e36de7a6e3ca1b473b193da () Term)
(declare-fun Tm_abs_b3c9e14ff62725efe199e615b44267f0 (Term Term) Term)
(declare-fun Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 (Term) Term)
(declare-fun Tm_abs_bc90518925c9dc636386b241e3b3ad55 (Term Term) Term)
(declare-fun Tm_abs_bca7de96708039b8a36669da00e715a3 (Term Term) Term)
(declare-fun Tm_abs_bfa363e59321f21d41fe1018f997d2fa (Term Term) Term)
(declare-fun Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 () Term)
(declare-fun Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa (Term Term) Term)
(declare-fun Tm_abs_c73611edb3be9bd898a0acfddae4ef35 () Term)
(declare-fun Tm_abs_c9780d93eeaff81cc902531fa39f68eb (Term Term) Term)
(declare-fun Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e (Term Term Term) Term)
(declare-fun Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 (Term Term) Term)
(declare-fun Tm_abs_d323499f3ec7f3919402fd3516eca35e (Term) Term)
(declare-fun Tm_abs_d64f006d1533aff2229ec0bf8d62da4b (Term) Term)
(declare-fun Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 () Term)
(declare-fun Tm_abs_de1f265863e6aef7d88920e02c8dc9cf (Term) Term)
(declare-fun Tm_abs_ded3021ca860463767f9f68f262fc957 () Term)
(declare-fun Tm_abs_dfe8b8c48241b7263d783a66f2a86511 (Term) Term)
(declare-fun Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 (Term Term Term) Term)
(declare-fun Tm_abs_eb3abe62f6106a97cb693a786161b424 (Term Term Term) Term)
(declare-fun Tm_abs_ec817f8cd782aa7907e72141ae619a8d (Term) Term)
(declare-fun Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 (Term Term Term) Term)
(declare-fun Tm_abs_f4379628b4e198c8b212959e7974b1e7 () Term)
; s: set a -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_02e66b651ee6f98be8e6f33408e7630d (Term) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; a: Prims.eqtype -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 (Term Term) Term)
(declare-fun Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 (Term Term) Term)
(declare-fun Tm_refine_c98c0277ea9580c9477053bc040aab5f (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3 () Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.mem @x0 @x1 @x2)
     (FStar.List.Tot.Base.mem.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named @fuel_irrelevance_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
; interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x1))
     (and
      ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x1)))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
; interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,13-166,19); use=FStar.FiniteSet.Base.fsti(166,9-166,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(166,13-166,19); use=FStar.FiniteSet.Base.fsti(166,9-166,20)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
    :qid FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
  :named FStar.FiniteSet.Base_interpretation_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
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
; Equation for FStar.FiniteSet.Base.all_finite_set_facts
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
     (FStar.FiniteSet.Base.all_finite_set_facts @u0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Prims.l_and
           (Prims.l_and
            (Prims.l_and
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.l_and
                 (Prims.l_and
                  (Prims.l_and
                   (Prims.l_and
                    (Prims.l_and
                     (Prims.l_and
                      (Prims.l_and
                       (Prims.l_and
                        (Prims.l_and
                         (Prims.l_and
                          (Prims.l_and
                           (Prims.l_and
                            (Prims.l_and
                             (Prims.l_and
                              (Prims.l_and
                               (Prims.l_and
                                (Prims.l_and
                                 (Prims.l_and
                                  (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
                                   Dummy_value)
                                  (FStar.FiniteSet.Base.length_zero_fact Dummy_value))
                                 (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value))
                                (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value))
                               (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value))
                              (FStar.FiniteSet.Base.insert_fact Dummy_value))
                             (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value))
                            (FStar.FiniteSet.Base.insert_contains_fact Dummy_value))
                           (FStar.FiniteSet.Base.insert_member_cardinality_fact Dummy_value))
                          (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact Dummy_value))
                         (FStar.FiniteSet.Base.union_contains_fact Dummy_value))
                        (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
                         Dummy_value))
                       (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
                        Dummy_value))
                      (FStar.FiniteSet.Base.union_of_disjoint_fact Dummy_value))
                     (FStar.FiniteSet.Base.intersection_contains_fact Dummy_value))
                    (FStar.FiniteSet.Base.union_idempotent_right_fact Dummy_value))
                   (FStar.FiniteSet.Base.union_idempotent_left_fact Dummy_value))
                  (FStar.FiniteSet.Base.intersection_idempotent_right_fact Dummy_value))
                 (FStar.FiniteSet.Base.intersection_idempotent_left_fact Dummy_value))
                (FStar.FiniteSet.Base.intersection_cardinality_fact Dummy_value))
               (FStar.FiniteSet.Base.difference_contains_fact Dummy_value))
              (FStar.FiniteSet.Base.difference_doesnt_include_fact Dummy_value))
             (FStar.FiniteSet.Base.difference_cardinality_fact Dummy_value))
            (FStar.FiniteSet.Base.subset_fact Dummy_value))
           (FStar.FiniteSet.Base.equal_fact Dummy_value))
          (FStar.FiniteSet.Base.equal_extensionality_fact Dummy_value))
         (FStar.FiniteSet.Base.disjoint_fact Dummy_value))
        (FStar.FiniteSet.Base.insert_remove_fact Dummy_value))
       (FStar.FiniteSet.Base.remove_insert_fact Dummy_value))
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact Dummy_value)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid defn_equation_FStar.FiniteSet.Base.all_finite_set_facts))
  :named defn_equation_FStar.FiniteSet.Base.all_finite_set_facts))
; Equation for FStar.FiniteSet.Base.difference_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
     (FStar.FiniteSet.Base.difference_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9a9925111eded2d594b8061e052188a0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_cardinality_fact))
; Equation for FStar.FiniteSet.Base.difference_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
     (FStar.FiniteSet.Base.difference_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_614899ea70c63f281968c3ef3775e082))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_contains_fact))
; Equation for FStar.FiniteSet.Base.difference_doesnt_include_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
     (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_1c8efbf7de1b13da0242e727bba831be))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named defn_equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; Equation for FStar.FiniteSet.Base.disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
     (FStar.FiniteSet.Base.disjoint_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b0c50d6719d1f2428a13f588d8825914))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.disjoint_fact))
  :named defn_equation_FStar.FiniteSet.Base.disjoint_fact))
; Equation for FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
     (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_35c28690bc18e850364e9a7409b15ae0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named defn_equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; Equation for FStar.FiniteSet.Base.equal_extensionality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
     (FStar.FiniteSet.Base.equal_extensionality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named defn_equation_FStar.FiniteSet.Base.equal_extensionality_fact))
; Equation for FStar.FiniteSet.Base.equal_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
     (FStar.FiniteSet.Base.equal_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2b732e474d0be9bfabae7af392d527b9))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.equal_fact))
  :named defn_equation_FStar.FiniteSet.Base.equal_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
     (FStar.FiniteSet.Base.insert_contains_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
     (FStar.FiniteSet.Base.insert_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_f4379628b4e198c8b212959e7974b1e7))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_contains_fact))
; Equation for FStar.FiniteSet.Base.insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
     (FStar.FiniteSet.Base.insert_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_25387e48948dfea511a0a1db4d011337))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_fact))
; Equation for FStar.FiniteSet.Base.insert_member_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
     (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2226c2b9d8afa24bce571d7925345c66))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_nonmember_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
     (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_4b9cb388d2197913b463b889e06d4be8))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_remove_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
     (FStar.FiniteSet.Base.insert_remove_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_002d73c928634d063f5655cba73a1565))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.insert_remove_fact))
  :named defn_equation_FStar.FiniteSet.Base.insert_remove_fact))
; Equation for FStar.FiniteSet.Base.intersection_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
     (FStar.FiniteSet.Base.intersection_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
; Equation for FStar.FiniteSet.Base.intersection_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
     (FStar.FiniteSet.Base.intersection_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_contains_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
     (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
     (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named defn_equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.length_zero_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
     (FStar.FiniteSet.Base.length_zero_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_0209af1c58be300a103c619a6669bbe8))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.length_zero_fact))
  :named defn_equation_FStar.FiniteSet.Base.length_zero_fact))
; Equation for FStar.FiniteSet.Base.remove_insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
     (FStar.FiniteSet.Base.remove_insert_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a8ceb1e4480f23925305c6501a006416))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.remove_insert_fact))
  :named defn_equation_FStar.FiniteSet.Base.remove_insert_fact))
; Equation for FStar.FiniteSet.Base.set_as_list_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
     (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
; Equation for FStar.FiniteSet.Base.singleton_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
     (FStar.FiniteSet.Base.singleton_cardinality_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ded3021ca860463767f9f68f262fc957))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
; Equation for FStar.FiniteSet.Base.singleton_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
     (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.singleton_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
     (FStar.FiniteSet.Base.singleton_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_05821454cc07a24e57af36af72bac3a0))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.singleton_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.singleton_contains_fact))
; Equation for FStar.FiniteSet.Base.subset_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
     (FStar.FiniteSet.Base.subset_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_6a8a5bdc854457badf1a968c870b7442))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.subset_fact))
  :named defn_equation_FStar.FiniteSet.Base.subset_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
     (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
     (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
     (FStar.FiniteSet.Base.union_contains_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_contains_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_contains_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
     (FStar.FiniteSet.Base.union_idempotent_left_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
     (FStar.FiniteSet.Base.union_idempotent_right_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.union_of_disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
     (FStar.FiniteSet.Base.union_of_disjoint_fact @u0)
     (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid defn_equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named defn_equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FiniteSet.Base.all_finite_set_facts
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
     ;; def=FStar.FiniteSet.Base.fsti(425,4-454,33); use=FStar.FiniteSet.Base.fsti(425,4-454,33)
     (and
      ;; def=FStar.FiniteSet.Base.fsti(425,4-425,39); use=FStar.FiniteSet.Base.fsti(425,4-425,39)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(425,4-425,39); use=FStar.FiniteSet.Base.fsti(425,4-425,39)
       (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(426,5-426,21); use=FStar.FiniteSet.Base.fsti(426,5-426,21)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(426,5-426,21); use=FStar.FiniteSet.Base.fsti(426,5-426,21)
       (FStar.FiniteSet.Base.length_zero_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(427,5-427,37); use=FStar.FiniteSet.Base.fsti(427,5-427,37)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(427,5-427,37); use=FStar.FiniteSet.Base.fsti(427,5-427,37)
       (FStar.FiniteSet.Base.singleton_contains_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(428,5-428,28); use=FStar.FiniteSet.Base.fsti(428,5-428,28)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(428,5-428,28); use=FStar.FiniteSet.Base.fsti(428,5-428,28)
       (FStar.FiniteSet.Base.singleton_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(429,5-429,31); use=FStar.FiniteSet.Base.fsti(429,5-429,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(429,5-429,31); use=FStar.FiniteSet.Base.fsti(429,5-429,31)
       (FStar.FiniteSet.Base.singleton_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(430,5-430,16); use=FStar.FiniteSet.Base.fsti(430,5-430,16)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(430,5-430,16); use=FStar.FiniteSet.Base.fsti(430,5-430,16)
       (FStar.FiniteSet.Base.insert_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(431,5-431,34); use=FStar.FiniteSet.Base.fsti(431,5-431,34)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(431,5-431,34); use=FStar.FiniteSet.Base.fsti(431,5-431,34)
       (FStar.FiniteSet.Base.insert_contains_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(432,5-432,25); use=FStar.FiniteSet.Base.fsti(432,5-432,25)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(432,5-432,25); use=FStar.FiniteSet.Base.fsti(432,5-432,25)
       (FStar.FiniteSet.Base.insert_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(433,5-433,35); use=FStar.FiniteSet.Base.fsti(433,5-433,35)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(433,5-433,35); use=FStar.FiniteSet.Base.fsti(433,5-433,35)
       (FStar.FiniteSet.Base.insert_member_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(434,5-434,38); use=FStar.FiniteSet.Base.fsti(434,5-434,38)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(434,5-434,38); use=FStar.FiniteSet.Base.fsti(434,5-434,38)
       (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(435,5-435,24); use=FStar.FiniteSet.Base.fsti(435,5-435,24)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(435,5-435,24); use=FStar.FiniteSet.Base.fsti(435,5-435,24)
       (FStar.FiniteSet.Base.union_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(436,5-436,52); use=FStar.FiniteSet.Base.fsti(436,5-436,52)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(436,5-436,52); use=FStar.FiniteSet.Base.fsti(436,5-436,52)
       (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(437,5-437,53); use=FStar.FiniteSet.Base.fsti(437,5-437,53)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(437,5-437,53); use=FStar.FiniteSet.Base.fsti(437,5-437,53)
       (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(438,5-438,27); use=FStar.FiniteSet.Base.fsti(438,5-438,27)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(438,5-438,27); use=FStar.FiniteSet.Base.fsti(438,5-438,27)
       (FStar.FiniteSet.Base.union_of_disjoint_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(439,5-439,31); use=FStar.FiniteSet.Base.fsti(439,5-439,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(439,5-439,31); use=FStar.FiniteSet.Base.fsti(439,5-439,31)
       (FStar.FiniteSet.Base.intersection_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(440,5-440,32); use=FStar.FiniteSet.Base.fsti(440,5-440,32)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(440,5-440,32); use=FStar.FiniteSet.Base.fsti(440,5-440,32)
       (FStar.FiniteSet.Base.union_idempotent_right_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(441,5-441,31); use=FStar.FiniteSet.Base.fsti(441,5-441,31)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(441,5-441,31); use=FStar.FiniteSet.Base.fsti(441,5-441,31)
       (FStar.FiniteSet.Base.union_idempotent_left_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(442,5-442,39); use=FStar.FiniteSet.Base.fsti(442,5-442,39)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(442,5-442,39); use=FStar.FiniteSet.Base.fsti(442,5-442,39)
       (FStar.FiniteSet.Base.intersection_idempotent_right_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(443,5-443,38); use=FStar.FiniteSet.Base.fsti(443,5-443,38)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(443,5-443,38); use=FStar.FiniteSet.Base.fsti(443,5-443,38)
       (FStar.FiniteSet.Base.intersection_idempotent_left_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(444,5-444,34); use=FStar.FiniteSet.Base.fsti(444,5-444,34)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(444,5-444,34); use=FStar.FiniteSet.Base.fsti(444,5-444,34)
       (FStar.FiniteSet.Base.intersection_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(445,5-445,29); use=FStar.FiniteSet.Base.fsti(445,5-445,29)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(445,5-445,29); use=FStar.FiniteSet.Base.fsti(445,5-445,29)
       (FStar.FiniteSet.Base.difference_contains_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(446,5-446,35); use=FStar.FiniteSet.Base.fsti(446,5-446,35)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(446,5-446,35); use=FStar.FiniteSet.Base.fsti(446,5-446,35)
       (FStar.FiniteSet.Base.difference_doesnt_include_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(447,5-447,32); use=FStar.FiniteSet.Base.fsti(447,5-447,32)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(447,5-447,32); use=FStar.FiniteSet.Base.fsti(447,5-447,32)
       (FStar.FiniteSet.Base.difference_cardinality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(448,5-448,16); use=FStar.FiniteSet.Base.fsti(448,5-448,16)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(448,5-448,16); use=FStar.FiniteSet.Base.fsti(448,5-448,16)
       (FStar.FiniteSet.Base.subset_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(449,5-449,15); use=FStar.FiniteSet.Base.fsti(449,5-449,15)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(449,5-449,15); use=FStar.FiniteSet.Base.fsti(449,5-449,15)
       (FStar.FiniteSet.Base.equal_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(450,5-450,30); use=FStar.FiniteSet.Base.fsti(450,5-450,30)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(450,5-450,30); use=FStar.FiniteSet.Base.fsti(450,5-450,30)
       (FStar.FiniteSet.Base.equal_extensionality_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(451,5-451,18); use=FStar.FiniteSet.Base.fsti(451,5-451,18)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(451,5-451,18); use=FStar.FiniteSet.Base.fsti(451,5-451,18)
       (FStar.FiniteSet.Base.disjoint_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(452,5-452,23); use=FStar.FiniteSet.Base.fsti(452,5-452,23)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(452,5-452,23); use=FStar.FiniteSet.Base.fsti(452,5-452,23)
       (FStar.FiniteSet.Base.insert_remove_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(453,5-453,23); use=FStar.FiniteSet.Base.fsti(453,5-453,23)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(453,5-453,23); use=FStar.FiniteSet.Base.fsti(453,5-453,23)
       (FStar.FiniteSet.Base.remove_insert_fact Dummy_value))
      ;; def=FStar.FiniteSet.Base.fsti(454,5-454,33); use=FStar.FiniteSet.Base.fsti(454,5-454,33)
      (Valid
       ;; def=FStar.FiniteSet.Base.fsti(454,5-454,33); use=FStar.FiniteSet.Base.fsti(454,5-454,33)
       (FStar.FiniteSet.Base.set_as_list_cardinality_fact Dummy_value))))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
      (FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid equation_FStar.FiniteSet.Base.all_finite_set_facts))
  :named equation_FStar.FiniteSet.Base.all_finite_set_facts))
; Equation for FStar.FiniteSet.Base.difference_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(365,2-367,89); use=FStar.FiniteSet.Base.fsti(365,2-367,89)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(366,6-367,89); use=FStar.FiniteSet.Base.fsti(366,6-367,89)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(366,6-366,132); use=FStar.FiniteSet.Base.fsti(366,6-366,132)
         (=
          (Prims.op_Addition
           (Prims.op_Addition
            (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3))
            (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x3 @x2)))
           (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(367,7-367,89); use=FStar.FiniteSet.Base.fsti(367,7-367,89)
         (=
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3))
          (Prims.op_Subtraction
           (FStar.FiniteSet.Base.cardinality @x1 @x2)
           (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3))))))
       :pattern
        ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.difference_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
      (FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.difference_cardinality_fact))
; Equation for FStar.FiniteSet.Base.difference_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(343,2-344,60); use=FStar.FiniteSet.Base.fsti(343,2-344,60)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(344,4-344,60); use=FStar.FiniteSet.Base.fsti(344,4-344,60)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(344,4-344,28); use=FStar.FiniteSet.Base.fsti(344,4-344,28)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(344,34-344,60); use=FStar.FiniteSet.Base.fsti(344,34-344,60)
         (and
          ;; def=FStar.FiniteSet.Base.fsti(344,34-344,42); use=FStar.FiniteSet.Base.fsti(344,34-344,42)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3))))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.difference_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
      (FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_contains_fact))
  :named equation_FStar.FiniteSet.Base.difference_contains_fact))
; Equation for FStar.FiniteSet.Base.difference_doesnt_include_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(352,2-353,47); use=FStar.FiniteSet.Base.fsti(352,2-353,47)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(353,4-353,12); use=FStar.FiniteSet.Base.fsti(353,4-353,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
        (not
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))))
       :pattern
        ((FStar.FiniteSet.Base.difference @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x3))
       :qid equation_FStar.FiniteSet.Base.difference_doesnt_include_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
      (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named equation_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; Equation for FStar.FiniteSet.Base.disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(402,2-403,99); use=FStar.FiniteSet.Base.fsti(402,2-403,99)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(403,4-403,99); use=FStar.FiniteSet.Base.fsti(403,4-403,99)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
          (FStar.FiniteSet.Base.disjoint @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x1)
            ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
            (or
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.disjoint_fact.2))))
       :pattern ((FStar.FiniteSet.Base.disjoint @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.disjoint_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
      (FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid equation_FStar.FiniteSet.Base.disjoint_fact))
  :named equation_FStar.FiniteSet.Base.disjoint_fact))
; Equation for FStar.FiniteSet.Base.empty_set_contains_no_elements_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(166,2-166,81); use=FStar.FiniteSet.Base.fsti(166,2-166,81)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.emptyset @x1)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.emptyset @x1)))
       :qid equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
      (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named equation_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; Equation for FStar.FiniteSet.Base.equal_extensionality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(393,2-394,28); use=FStar.FiniteSet.Base.fsti(393,2-394,28)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
          (FStar.FiniteSet.Base.equal @x1 @x2 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(394,20-394,28); use=FStar.FiniteSet.Base.fsti(394,20-394,28)
        (= @x2 @x3))
       :pattern ((FStar.FiniteSet.Base.equal @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.equal_extensionality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
      (FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named equation_FStar.FiniteSet.Base.equal_extensionality_fact))
; Equation for FStar.FiniteSet.Base.equal_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(384,2-385,86); use=FStar.FiniteSet.Base.fsti(384,2-385,86)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(385,4-385,86); use=FStar.FiniteSet.Base.fsti(385,4-385,86)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
          (FStar.FiniteSet.Base.equal @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x1)
            ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
            (iff
             ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
             ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3))))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.equal_fact.2))))
       :pattern ((FStar.FiniteSet.Base.equal @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.equal_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
      (FStar.FiniteSet.Base.equal_fact @u0))
    :qid equation_FStar.FiniteSet.Base.equal_fact))
  :named equation_FStar.FiniteSet.Base.equal_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(215,2-216,22); use=FStar.FiniteSet.Base.fsti(215,2-216,22)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(216,4-216,22); use=FStar.FiniteSet.Base.fsti(216,4-216,22)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x3 @x2))
       :qid equation_FStar.FiniteSet.Base.insert_contains_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
      (FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named equation_FStar.FiniteSet.Base.insert_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.insert_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(224,2-225,34); use=FStar.FiniteSet.Base.fsti(224,2-225,34)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(225,4-225,11); use=FStar.FiniteSet.Base.fsti(225,4-225,11)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(225,16-225,34); use=FStar.FiniteSet.Base.fsti(225,16-225,34)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x3 @x2) (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
       :qid equation_FStar.FiniteSet.Base.insert_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
      (FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_contains_fact))
  :named equation_FStar.FiniteSet.Base.insert_contains_fact))
; Equation for FStar.FiniteSet.Base.insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(206,2-207,45); use=FStar.FiniteSet.Base.fsti(206,2-207,45)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(207,4-207,45); use=FStar.FiniteSet.Base.fsti(207,4-207,45)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(207,4-207,22); use=FStar.FiniteSet.Base.fsti(207,4-207,22)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
         ;; def=FStar.FiniteSet.Base.fsti(207,28-207,45); use=FStar.FiniteSet.Base.fsti(207,28-207,45)
         (or
          ;; def=FStar.FiniteSet.Base.fsti(207,28-207,34); use=FStar.FiniteSet.Base.fsti(207,28-207,34)
          (= @x4 @x3)
          ;; def=FStar.FiniteSet.Base.fsti(207,38-207,45); use=FStar.FiniteSet.Base.fsti(207,38-207,45)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
      (FStar.FiniteSet.Base.insert_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_fact))
  :named equation_FStar.FiniteSet.Base.insert_fact))
; Equation for FStar.FiniteSet.Base.insert_member_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(233,2-234,56); use=FStar.FiniteSet.Base.fsti(233,2-234,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(234,4-234,11); use=FStar.FiniteSet.Base.fsti(234,4-234,11)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(234,16-234,56); use=FStar.FiniteSet.Base.fsti(234,16-234,56)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))
         (FStar.FiniteSet.Base.cardinality @x1 @x2)))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_member_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
      (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_nonmember_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(242,2-243,66); use=FStar.FiniteSet.Base.fsti(242,2-243,66)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 @x1)
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2))))
        ;; def=FStar.FiniteSet.Base.fsti(243,22-243,66); use=FStar.FiniteSet.Base.fsti(243,22-243,66)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2))
         (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 1))))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))
       :qid equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
      (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; Equation for FStar.FiniteSet.Base.insert_remove_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(408,2-409,49); use=FStar.FiniteSet.Base.fsti(408,2-409,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 @x1)
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(409,4-409,18); use=FStar.FiniteSet.Base.fsti(409,4-409,18)
         (= (FStar.FiniteSet.Base.mem @x1 @x2 @x3) (BoxBool true)))
        ;; def=FStar.FiniteSet.Base.fsti(409,23-409,49); use=FStar.FiniteSet.Base.fsti(409,23-409,49)
        (= (FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x3)) @x3))
       :pattern ((FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.insert_remove_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
      (FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid equation_FStar.FiniteSet.Base.insert_remove_fact))
  :named equation_FStar.FiniteSet.Base.insert_remove_fact))
; Equation for FStar.FiniteSet.Base.intersection_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(334,2-335,98); use=FStar.FiniteSet.Base.fsti(334,2-335,98)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(335,4-335,98); use=FStar.FiniteSet.Base.fsti(335,4-335,98)
        (=
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 @x2)
          (FStar.FiniteSet.Base.cardinality @x1 @x3))))
       :pattern
        ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
      (FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.intersection_cardinality_fact))
; Equation for FStar.FiniteSet.Base.intersection_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(289,2-290,56); use=FStar.FiniteSet.Base.fsti(289,2-290,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(290,4-290,56); use=FStar.FiniteSet.Base.fsti(290,4-290,56)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(290,4-290,30); use=FStar.FiniteSet.Base.fsti(290,4-290,30)
         (BoxBool_proj_0
          (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(290,36-290,56); use=FStar.FiniteSet.Base.fsti(290,36-290,56)
         (and
          ;; def=FStar.FiniteSet.Base.fsti(290,36-290,44); use=FStar.FiniteSet.Base.fsti(290,36-290,44)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          ;; def=FStar.FiniteSet.Base.fsti(290,48-290,56); use=FStar.FiniteSet.Base.fsti(290,48-290,56)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
      (FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_contains_fact))
  :named equation_FStar.FiniteSet.Base.intersection_contains_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(325,2-326,62); use=FStar.FiniteSet.Base.fsti(325,2-326,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(326,4-326,62); use=FStar.FiniteSet.Base.fsti(326,4-326,62)
        (=
         (FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3))
         (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :pattern
        ((FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
      (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named equation_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.intersection_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(316,2-317,62); use=FStar.FiniteSet.Base.fsti(316,2-317,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(317,4-317,62); use=FStar.FiniteSet.Base.fsti(317,4-317,62)
        (=
         (FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3) @x3)
         (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
       :pattern
        ((FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3) @x3))
       :qid equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
      (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named equation_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.length_zero_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(175,2-177,52); use=FStar.FiniteSet.Base.fsti(175,2-177,52)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(176,6-177,52); use=FStar.FiniteSet.Base.fsti(176,6-177,52)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(176,6-176,44); use=FStar.FiniteSet.Base.fsti(176,6-176,44)
         (iff
          ;; def=FStar.FiniteSet.Base.fsti(176,7-176,24); use=FStar.FiniteSet.Base.fsti(176,7-176,24)
          (= (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0))
          ;; def=FStar.FiniteSet.Base.fsti(176,30-176,43); use=FStar.FiniteSet.Base.fsti(176,30-176,43)
          (= @x2 (FStar.FiniteSet.Base.emptyset @x1)))
         ;; def=FStar.FiniteSet.Base.fsti(177,7-177,52); use=FStar.FiniteSet.Base.fsti(177,7-177,52)
         (iff
          ;; def=FStar.FiniteSet.Base.fsti(177,8-177,26); use=FStar.FiniteSet.Base.fsti(177,8-177,26)
          (not (= (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 0)))
          ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
          (exists ((@x3 Term))
           (! (and
             (HasType @x3 @x1)
             ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 @x2)))
            :qid equation_FStar.FiniteSet.Base.length_zero_fact.2)))))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 @x2))
       :qid equation_FStar.FiniteSet.Base.length_zero_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
      (FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid equation_FStar.FiniteSet.Base.length_zero_fact))
  :named equation_FStar.FiniteSet.Base.length_zero_fact))
; Equation for FStar.FiniteSet.Base.remove
;;; Fact-ids: Name FStar.FiniteSet.Base.remove; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(144,4-144,10); use=FStar.FiniteSet.Base.fsti(144,4-144,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FiniteSet.Base.remove @x0 @x1 @x2)
     (FStar.FiniteSet.Base.difference @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 @x2))
    :qid equation_FStar.FiniteSet.Base.remove))
  :named equation_FStar.FiniteSet.Base.remove))
; Equation for FStar.FiniteSet.Base.remove_insert_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(412,2-413,50); use=FStar.FiniteSet.Base.fsti(412,2-413,50)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 @x1)
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(413,4-413,19); use=FStar.FiniteSet.Base.fsti(413,4-413,19)
         (= (FStar.FiniteSet.Base.mem @x1 @x2 @x3) (BoxBool false)))
        ;; def=FStar.FiniteSet.Base.fsti(413,24-413,50); use=FStar.FiniteSet.Base.fsti(413,24-413,50)
        (= (FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)) @x3))
       :pattern ((FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.remove_insert_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
      (FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid equation_FStar.FiniteSet.Base.remove_insert_fact))
  :named equation_FStar.FiniteSet.Base.remove_insert_fact))
; Equation for FStar.FiniteSet.Base.set_as_list_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(416,2-417,46); use=FStar.FiniteSet.Base.fsti(416,2-417,46)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(417,4-417,46); use=FStar.FiniteSet.Base.fsti(417,4-417,46)
        (=
         (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x2))
         (FStar.FiniteSet.Base.cardinality @x1 @x2)))
       :pattern
        ((FStar.List.Tot.Base.length.fuel_instrumented
          ZFuel
          U_zero
          @x1
          (FStar.FiniteSet.Base.set_as_list @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
      (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
; Equation for FStar.FiniteSet.Base.singleton_cardinality_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(198,2-198,94); use=FStar.FiniteSet.Base.fsti(198,2-198,94)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(198,65-198,94); use=FStar.FiniteSet.Base.fsti(198,65-198,94)
        (=
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x2))
         (BoxInt 1)))
       :pattern ((FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.singleton_cardinality_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
      (FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named equation_FStar.FiniteSet.Base.singleton_cardinality_fact))
; Equation for FStar.FiniteSet.Base.singleton_contains_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(184,2-184,70); use=FStar.FiniteSet.Base.fsti(184,2-184,70)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(184,51-184,70); use=FStar.FiniteSet.Base.fsti(184,51-184,70)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x2 (FStar.FiniteSet.Base.singleton @x1 @x2))))
       :pattern ((FStar.FiniteSet.Base.singleton @x1 @x2))
       :qid equation_FStar.FiniteSet.Base.singleton_contains_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
      (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named equation_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; Equation for FStar.FiniteSet.Base.singleton_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(191,2-191,97); use=FStar.FiniteSet.Base.fsti(191,2-191,97)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(191,66-191,97); use=FStar.FiniteSet.Base.fsti(191,66-191,97)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(191,66-191,85); use=FStar.FiniteSet.Base.fsti(191,66-191,85)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.singleton @x1 @x2)))
         ;; def=FStar.FiniteSet.Base.fsti(191,91-191,97); use=FStar.FiniteSet.Base.fsti(191,91-191,97)
         (= @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x3 (FStar.FiniteSet.Base.singleton @x1 @x2)))
       :qid equation_FStar.FiniteSet.Base.singleton_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
      (FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.singleton_contains_fact))
  :named equation_FStar.FiniteSet.Base.singleton_contains_fact))
; Equation for FStar.FiniteSet.Base.subset_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(375,2-376,86); use=FStar.FiniteSet.Base.fsti(375,2-376,86)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(376,4-376,86); use=FStar.FiniteSet.Base.fsti(376,4-376,86)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
          (FStar.FiniteSet.Base.subset @x1 @x2 @x3))
         ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 @x1)
             ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
             (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
            ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
            (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x2))
           :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 @x3))
           :qid equation_FStar.FiniteSet.Base.subset_fact.2))))
       :pattern ((FStar.FiniteSet.Base.subset @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.subset_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
      (FStar.FiniteSet.Base.subset_fact @u0))
    :qid equation_FStar.FiniteSet.Base.subset_fact))
  :named equation_FStar.FiniteSet.Base.subset_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(260,2-261,36); use=FStar.FiniteSet.Base.fsti(260,2-261,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(261,4-261,12); use=FStar.FiniteSet.Base.fsti(261,4-261,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2)))
        ;; def=FStar.FiniteSet.Base.fsti(261,17-261,36); use=FStar.FiniteSet.Base.fsti(261,17-261,36)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3))))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
       :qid equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
      (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(269,2-270,36); use=FStar.FiniteSet.Base.fsti(269,2-270,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1)
         ;; def=FStar.FiniteSet.Base.fsti(270,4-270,12); use=FStar.FiniteSet.Base.fsti(270,4-270,12)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(270,17-270,36); use=FStar.FiniteSet.Base.fsti(270,17-270,36)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3))))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3) (FStar.FiniteSet.Base.mem @x1 @x4 @x3))
       :qid equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
      (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; Equation for FStar.FiniteSet.Base.union_contains_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(251,2-252,49); use=FStar.FiniteSet.Base.fsti(251,2-252,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         (HasType @x4 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(252,4-252,49); use=FStar.FiniteSet.Base.fsti(252,4-252,49)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(252,4-252,23); use=FStar.FiniteSet.Base.fsti(252,4-252,23)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
         ;; def=FStar.FiniteSet.Base.fsti(252,29-252,49); use=FStar.FiniteSet.Base.fsti(252,29-252,49)
         (or
          ;; def=FStar.FiniteSet.Base.fsti(252,29-252,37); use=FStar.FiniteSet.Base.fsti(252,29-252,37)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x2))
          ;; def=FStar.FiniteSet.Base.fsti(252,41-252,49); use=FStar.FiniteSet.Base.fsti(252,41-252,49)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x1 @x4 @x3)))))
       :pattern ((FStar.FiniteSet.Base.mem @x1 @x4 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.union_contains_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
      (FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_contains_fact))
  :named equation_FStar.FiniteSet.Base.union_contains_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_left_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(307,2-308,41); use=FStar.FiniteSet.Base.fsti(307,2-308,41)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(308,4-308,41); use=FStar.FiniteSet.Base.fsti(308,4-308,41)
        (=
         (FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x3))
         (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :qid equation_FStar.FiniteSet.Base.union_idempotent_left_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
      (FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named equation_FStar.FiniteSet.Base.union_idempotent_left_fact))
; Equation for FStar.FiniteSet.Base.union_idempotent_right_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(298,2-299,41); use=FStar.FiniteSet.Base.fsti(298,2-299,41)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(299,4-299,41); use=FStar.FiniteSet.Base.fsti(299,4-299,41)
        (=
         (FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3)
         (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
       :pattern ((FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3))
       :qid equation_FStar.FiniteSet.Base.union_idempotent_right_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
      (FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named equation_FStar.FiniteSet.Base.union_idempotent_right_fact))
; Equation for FStar.FiniteSet.Base.union_of_disjoint_fact
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
     (Valid
      ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
     ;; def=FStar.FiniteSet.Base.fsti(280,2-281,93); use=FStar.FiniteSet.Base.fsti(280,2-281,93)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 Prims.eqtype)
         (HasType @x2 (FStar.FiniteSet.Base.set @x1))
         (HasType @x3 (FStar.FiniteSet.Base.set @x1))
         ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
         (Valid
          ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
          (FStar.FiniteSet.Base.disjoint @x1 @x2 @x3)))
        ;; def=FStar.FiniteSet.Base.fsti(281,23-281,93); use=FStar.FiniteSet.Base.fsti(281,23-281,93)
        (and
         ;; def=FStar.FiniteSet.Base.fsti(281,23-281,56); use=FStar.FiniteSet.Base.fsti(281,23-281,56)
         (= (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x2) @x3)
         ;; def=FStar.FiniteSet.Base.fsti(281,60-281,93); use=FStar.FiniteSet.Base.fsti(281,60-281,93)
         (= (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x3) @x3) @x2)))
       :pattern ((FStar.FiniteSet.Base.union @x1 @x2 @x3))
       :qid equation_FStar.FiniteSet.Base.union_of_disjoint_fact.1)))
    :pattern
     (;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
      (FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named equation_FStar.FiniteSet.Base.union_of_disjoint_fact))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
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
; Equation for Pulse.Lib.RWLock.frac
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! (= Pulse.Lib.RWLock.frac Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3)
  :named equation_Pulse.Lib.RWLock.frac))
; Equation for Pulse.Lib.RWLock.index_set
;;; Fact-ids: Name Pulse.Lib.RWLock.index_set; Namespace Pulse.Lib.RWLock
(assert
 (! (= Pulse.Lib.RWLock.index_set (FStar.FiniteSet.Base.set Prims.nat))
  :named equation_Pulse.Lib.RWLock.index_set))
; Equation for fuel-instrumented recursive function: FStar.FiniteSet.Base.list_nonrepeating
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (=
      (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (is-Prims.Nil @lb3)
        (BoxBool true)
        (ite
         (is-Prims.Cons @lb3)
         (Prims.op_AmpAmp
          (Prims.op_Negation
           (FStar.List.Tot.Base.mem @x1 (Prims.Cons_@hd @lb3) (Prims.Cons_@tl @lb3)))
          (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 (Prims.Cons_@tl @lb3)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named equation_with_fuel_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.mem
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool false)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb4) @x2)))
          (ite
           (= @lb5 (BoxBool true))
           (BoxBool true)
           (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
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
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.frac (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.RWLock.frac))
; function token typing
;;; Fact-ids: Name Pulse.Lib.RWLock.index_set; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.index_set (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.RWLock.index_set))
; haseq for Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fsti(63,9-63,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1))))
    :qid haseqTm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named haseqTm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
; haseq for Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(140,9-140,24); use=FStar.FiniteSet.Base.fsti(140,9-140,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x0 @x1)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x0 @x1))))
    :qid haseqTm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
  :named haseqTm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
; haseq for Tm_refine_c98c0277ea9580c9477053bc040aab5f
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(139,24-139,53); use=FStar.FiniteSet.Base.fsti(139,24-139,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0)))
     (Valid (Prims.hasEq U_zero (FStar.FiniteSet.Base.set @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0))))
    :qid haseqTm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named haseqTm_refine_c98c0277ea9580c9477053bc040aab5f))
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
; haseq for Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
; interpretation_Tm_abs_002d73c928634d063f5655cba73a1565
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,21-409,49); use=FStar.FiniteSet.Base.fsti(408,21-409,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_002d73c928634d063f5655cba73a1565 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0)))
    :pattern ((ApplyTT Tm_abs_002d73c928634d063f5655cba73a1565 @x0))
    :qid interpretation_Tm_abs_002d73c928634d063f5655cba73a1565))
  :named interpretation_Tm_abs_002d73c928634d063f5655cba73a1565))
; interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_0209af1c58be300a103c619a6669bbe8 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0)))
    :pattern ((ApplyTT Tm_abs_0209af1c58be300a103c619a6669bbe8 @x0))
    :qid interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8))
  :named interpretation_Tm_abs_0209af1c58be300a103c619a6669bbe8))
; interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x1) @x0))
    :qid interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
  :named interpretation_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
; interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,21-191,97); use=FStar.FiniteSet.Base.fsti(191,21-191,97)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_05821454cc07a24e57af36af72bac3a0 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0)))
    :pattern ((ApplyTT Tm_abs_05821454cc07a24e57af36af72bac3a0 @x0))
    :qid interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0))
  :named interpretation_Tm_abs_05821454cc07a24e57af36af72bac3a0))
; interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
  :named interpretation_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
; interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x2) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.singleton @x1 @x2)))
      (Prims.eq2 U_zero @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
  :named interpretation_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
; interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.subset @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
  :named interpretation_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
; interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x1) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.singleton @x1 @x0))))
    :pattern ((ApplyTT (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x1) @x0))
    :qid interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
  :named interpretation_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
; interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,21-335,98); use=FStar.FiniteSet.Base.fsti(334,21-335,98)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0)))
    :pattern ((ApplyTT Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c @x0))
    :qid interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
  :named interpretation_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
; interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x1) @x0))
    :qid interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
  :named interpretation_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
; interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t
       (Prims.op_Equality
        Prims.nat
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))
        (FStar.FiniteSet.Base.cardinality @x1 @x2)))))
    :pattern ((ApplyTT (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
  :named interpretation_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
; interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,21-353,47); use=FStar.FiniteSet.Base.fsti(352,21-353,47)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_1c8efbf7de1b13da0242e727bba831be @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0)))
    :pattern ((ApplyTT Tm_abs_1c8efbf7de1b13da0242e727bba831be @x0))
    :qid interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
  :named interpretation_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
; interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x1) @x0))
    :qid interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
  :named interpretation_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
; interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))
        (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x1 @x2) (BoxInt 1))))))
    :pattern ((ApplyTT (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827))
  :named interpretation_Tm_abs_1f02c590bfc80868a684ab72753df827))
; interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x2) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f))
  :named interpretation_Tm_abs_1f3333750372e9eab192f269abe62a4f))
; interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.difference @x1 @x2 @x3)))
      (Prims.l_and
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))))
    :pattern ((ApplyTT (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
  :named interpretation_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
; interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,21-234,56); use=FStar.FiniteSet.Base.fsti(233,21-234,56)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2226c2b9d8afa24bce571d7925345c66 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0)))
    :pattern ((ApplyTT Tm_abs_2226c2b9d8afa24bce571d7925345c66 @x0))
    :qid interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
  :named interpretation_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
; interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x1) @x0))
    :qid interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92))
  :named interpretation_Tm_abs_2351f3e974c9368997c2f743f0392e92))
; interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x1) @x0))
    :qid interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
  :named interpretation_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
; interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,21-207,45); use=FStar.FiniteSet.Base.fsti(206,21-207,45)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_25387e48948dfea511a0a1db4d011337 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0)))
    :pattern ((ApplyTT Tm_abs_25387e48948dfea511a0a1db4d011337 @x0))
    :qid interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337))
  :named interpretation_Tm_abs_25387e48948dfea511a0a1db4d011337))
; interpretation_Tm_abs_25c979e081dfd298722e301dba16738d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.union @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x0)
      (FStar.FiniteSet.Base.union @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x2) @x0))
    :qid interpretation_Tm_abs_25c979e081dfd298722e301dba16738d))
  :named interpretation_Tm_abs_25c979e081dfd298722e301dba16738d))
; interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.disjoint @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
  :named interpretation_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
; interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_25c979e081dfd298722e301dba16738d @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x1) @x0))
    :qid interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
  :named interpretation_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
; interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x1) @x0))
    :qid interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
  :named interpretation_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
; interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,21-385,86); use=FStar.FiniteSet.Base.fsti(384,21-385,86)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2b732e474d0be9bfabae7af392d527b9 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0)))
    :pattern ((ApplyTT Tm_abs_2b732e474d0be9bfabae7af392d527b9 @x0))
    :qid interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
  :named interpretation_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
; interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_Equality Prims.bool (FStar.FiniteSet.Base.mem @x1 @x2 @x0) (BoxBool false)))
      (Prims.eq2
       U_zero
       (FStar.FiniteSet.Base.set @x1)
       (FStar.FiniteSet.Base.remove @x1 @x2 (FStar.FiniteSet.Base.insert @x1 @x2 @x0))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
  :named interpretation_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
; interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0)))
    :pattern ((ApplyTT Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 @x0))
    :qid interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
  :named interpretation_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
; interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
  :named interpretation_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
; interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x1) @x0)
     (Prims.l_and
      (Prims.l_iff
       (Prims.b2t
        (Prims.op_Equality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x0) (BoxInt 0)))
       (Prims.eq2 U_zero (FStar.FiniteSet.Base.set @x1) @x0 (FStar.FiniteSet.Base.emptyset @x1)))
      (Prims.l_iff
       (Prims.b2t
        (Prims.op_disEquality Prims.int (FStar.FiniteSet.Base.cardinality @x1 @x0) (BoxInt 0)))
       (Prims.l_Exists U_zero @x1 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x1 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x1) @x0))
    :qid interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
  :named interpretation_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
; interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x2) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0))
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x1 @x2)
        (FStar.FiniteSet.Base.cardinality @x1 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
  :named interpretation_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
; interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x1) @x0))
    :qid interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
  :named interpretation_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
; interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_35c28690bc18e850364e9a7409b15ae0 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0)))
    :pattern ((ApplyTT Tm_abs_35c28690bc18e850364e9a7409b15ae0 @x0))
    :qid interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
  :named interpretation_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
; interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,21-216,22); use=FStar.FiniteSet.Base.fsti(215,21-216,22)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0)))
    :pattern ((ApplyTT Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead @x0))
    :qid interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
  :named interpretation_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
; interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))
      (Prims.l_or
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66))
  :named interpretation_Tm_abs_3e350befd8a9204a46e0b07217193a66))
; interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,33-261,36); use=FStar.FiniteSet.Base.fsti(260,33-261,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_44ceaa160d9591ed9fab79772911965c @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_44ceaa160d9591ed9fab79772911965c @x1) @x0))
    :qid interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c))
  :named interpretation_Tm_abs_44ceaa160d9591ed9fab79772911965c))
; interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x2) @x0)
     (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x0 @x2))))
    :pattern ((ApplyTT (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
  :named interpretation_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
; interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x1) @x0))
    :qid interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
  :named interpretation_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
; interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_Equality Prims.bool (FStar.FiniteSet.Base.mem @x1 @x2 @x0) (BoxBool true)))
      (Prims.eq2
       U_zero
       (FStar.FiniteSet.Base.set @x1)
       (FStar.FiniteSet.Base.insert @x1 @x2 (FStar.FiniteSet.Base.remove @x1 @x2 @x0))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x2) @x0))
    :qid interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
  :named interpretation_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
; interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,21-243,66); use=FStar.FiniteSet.Base.fsti(242,21-243,66)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_4b9cb388d2197913b463b889e06d4be8 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0)))
    :pattern ((ApplyTT Tm_abs_4b9cb388d2197913b463b889e06d4be8 @x0))
    :qid interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
  :named interpretation_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
; interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,33-353,47); use=FStar.FiniteSet.Base.fsti(352,33-353,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x1) @x0))
    :qid interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
  :named interpretation_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
; interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,33-270,36); use=FStar.FiniteSet.Base.fsti(269,33-270,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x1) @x0))
    :qid interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
  :named interpretation_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
; interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.intersection @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0) @x0)
      (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
  :named interpretation_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
; interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x1) @x0))
    :qid interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
  :named interpretation_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
; interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,21-344,60); use=FStar.FiniteSet.Base.fsti(343,21-344,60)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_614899ea70c63f281968c3ef3775e082 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0)))
    :pattern ((ApplyTT Tm_abs_614899ea70c63f281968c3ef3775e082 @x0))
    :qid interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082))
  :named interpretation_Tm_abs_614899ea70c63f281968c3ef3775e082))
; interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x2) @x0)
     (Prims.l_imp
      (FStar.FiniteSet.Base.disjoint @x1 @x2 @x0)
      (Prims.l_and
       (Prims.eq2
        U_zero
        (FStar.FiniteSet.Base.set @x1)
        (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x2)
        @x0)
       (Prims.eq2
        U_zero
        (FStar.FiniteSet.Base.set @x1)
        (FStar.FiniteSet.Base.difference @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0) @x0)
        @x2))))
    :pattern ((ApplyTT (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
  :named interpretation_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
; interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,33-344,60); use=FStar.FiniteSet.Base.fsti(343,33-344,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x1) @x0))
    :qid interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
  :named interpretation_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
; interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,21-376,86); use=FStar.FiniteSet.Base.fsti(375,21-376,86)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_6a8a5bdc854457badf1a968c870b7442 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0)))
    :pattern ((ApplyTT Tm_abs_6a8a5bdc854457badf1a968c870b7442 @x0))
    :qid interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
  :named interpretation_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
; interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,32-225,34); use=FStar.FiniteSet.Base.fsti(224,32-225,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x1) @x0))
    :qid interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
  :named interpretation_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
; interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_6cb311574e99d6639e3074dc0669842a @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a))
  :named interpretation_Tm_abs_6cb311574e99d6639e3074dc0669842a))
; interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x1) @x0))
    :qid interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
  :named interpretation_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
; interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
  :named interpretation_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
; interpretation_Tm_abs_7496333d6afa32ad453db7953de61374
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7496333d6afa32ad453db7953de61374))
  :named interpretation_Tm_abs_7496333d6afa32ad453db7953de61374))
; interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,21-270,36); use=FStar.FiniteSet.Base.fsti(269,21-270,36)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_75e468fe3e835ccbd205b7b44045c8fd @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0)))
    :pattern ((ApplyTT Tm_abs_75e468fe3e835ccbd205b7b44045c8fd @x0))
    :qid interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
  :named interpretation_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
; interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x1 @x2) @x0))
    :qid interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
  :named interpretation_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
; interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x3 @x2)))))
    :pattern ((ApplyTT (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899))
  :named interpretation_Tm_abs_8c4f78e2e8773710c8a7500879581899))
; interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_925234d6412dafee6bac6b280228a3ed @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_925234d6412dafee6bac6b280228a3ed @x1) @x0))
    :qid interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed))
  :named interpretation_Tm_abs_925234d6412dafee6bac6b280228a3ed))
; interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_1f02c590bfc80868a684ab72753df827 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x1) @x0))
    :qid interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
  :named interpretation_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
; interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x1) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.singleton @x1 @x0))
       (BoxInt 1))))
    :pattern ((ApplyTT (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x1) @x0))
    :qid interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
  :named interpretation_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
; interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.intersection @x1 @x2 @x3)))
      (Prims.l_and
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
       (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
  :named interpretation_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
; interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.intersection @x1 @x2 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0))
      (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
  :named interpretation_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
; interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,21-281,93); use=FStar.FiniteSet.Base.fsti(280,21-281,93)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0)))
    :pattern ((ApplyTT Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 @x0))
    :qid interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
  :named interpretation_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
; interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,33-252,49); use=FStar.FiniteSet.Base.fsti(251,33-252,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x1) @x0))
    :qid interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429))
  :named interpretation_Tm_abs_995c6ef40612f845137b6adef9a5d429))
; interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,21-367,89); use=FStar.FiniteSet.Base.fsti(365,21-367,89)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_9a9925111eded2d594b8061e052188a0 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0)))
    :pattern ((ApplyTT Tm_abs_9a9925111eded2d594b8061e052188a0 @x0))
    :qid interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0))
  :named interpretation_Tm_abs_9a9925111eded2d594b8061e052188a0))
; interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,21-252,49); use=FStar.FiniteSet.Base.fsti(251,21-252,49)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_9e103e1a1c7618d97cea7622fc181e64 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0)))
    :pattern ((ApplyTT Tm_abs_9e103e1a1c7618d97cea7622fc181e64 @x0))
    :qid interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
  :named interpretation_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
; interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,21-261,36); use=FStar.FiniteSet.Base.fsti(260,21-261,36)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_44ceaa160d9591ed9fab79772911965c @x0)))
    :pattern ((ApplyTT Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff @x0))
    :qid interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
  :named interpretation_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
; interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,32-207,45); use=FStar.FiniteSet.Base.fsti(206,32-207,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x1) @x0))
    :qid interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
  :named interpretation_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
; interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x3 @x2)))))
    :pattern ((ApplyTT (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
  :named interpretation_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
; interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,21-394,28); use=FStar.FiniteSet.Base.fsti(393,21-394,28)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a81688f3fa539788bea288c8cfb70a6c @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0)))
    :pattern ((ApplyTT Tm_abs_a81688f3fa539788bea288c8cfb70a6c @x0))
    :qid interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
  :named interpretation_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
; interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,21-413,50); use=FStar.FiniteSet.Base.fsti(412,21-413,50)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_a8ceb1e4480f23925305c6501a006416 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0)))
    :pattern ((ApplyTT Tm_abs_a8ceb1e4480f23925305c6501a006416 @x0))
    :qid interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416))
  :named interpretation_Tm_abs_a8ceb1e4480f23925305c6501a006416))
; interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0)))
    :pattern ((ApplyTT Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 @x0))
    :qid interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
  :named interpretation_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
; interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,21-326,62); use=FStar.FiniteSet.Base.fsti(325,21-326,62)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_925234d6412dafee6bac6b280228a3ed @x0)))
    :pattern ((ApplyTT Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a @x0))
    :qid interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
  :named interpretation_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
; interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,33-290,56); use=FStar.FiniteSet.Base.fsti(289,33-290,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x1) @x0))
    :qid interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
  :named interpretation_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
; interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x2) @x0)
     (Prims.l_iff
      (FStar.FiniteSet.Base.equal @x1 @x2 @x0)
      (Prims.l_Forall U_zero @x1 (Tm_abs_7496333d6afa32ad453db7953de61374 @x1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x1 @x2) @x0))
    :qid interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
  :named interpretation_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
; interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,21-403,99); use=FStar.FiniteSet.Base.fsti(402,21-403,99)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_b0c50d6719d1f2428a13f588d8825914 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0)))
    :pattern ((ApplyTT Tm_abs_b0c50d6719d1f2428a13f588d8825914 @x0))
    :qid interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
  :named interpretation_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
; interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,21-317,62); use=FStar.FiniteSet.Base.fsti(316,21-317,62)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_b2acadf15e36de7a6e3ca1b473b193da @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0)))
    :pattern ((ApplyTT Tm_abs_b2acadf15e36de7a6e3ca1b473b193da @x0))
    :qid interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
  :named interpretation_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
; interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x2) @x0)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (Prims.op_Addition
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x0))
          (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x0 @x2)))
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.union @x1 @x2 @x0))))
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.difference @x1 @x2 @x0))
        (Prims.op_Subtraction
         (FStar.FiniteSet.Base.cardinality @x1 @x2)
         (FStar.FiniteSet.Base.cardinality @x1 (FStar.FiniteSet.Base.intersection @x1 @x2 @x0)))))))
    :pattern ((ApplyTT (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
  :named interpretation_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
; interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x1) @x0))
    :qid interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
  :named interpretation_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
; interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (FStar.FiniteSet.Base.union @x1 @x2 (FStar.FiniteSet.Base.union @x1 @x2 @x0))
      (FStar.FiniteSet.Base.union @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
  :named interpretation_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
; interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x2) @x0)
     (Prims.l_imp
      (FStar.FiniteSet.Base.equal @x1 @x2 @x0)
      (Prims.eq2 U_zero (FStar.FiniteSet.Base.set @x1) @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bca7de96708039b8a36669da00e715a3 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3))
  :named interpretation_Tm_abs_bca7de96708039b8a36669da00e715a3))
; interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x1 @x2) @x0))
    :qid interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
  :named interpretation_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
; interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,21-308,41); use=FStar.FiniteSet.Base.fsti(307,21-308,41)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0)))
    :pattern ((ApplyTT Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 @x0))
    :qid interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
  :named interpretation_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
; interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x1 @x2) @x0))
    :qid interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
  :named interpretation_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
; interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,21-290,56); use=FStar.FiniteSet.Base.fsti(289,21-290,56)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_c73611edb3be9bd898a0acfddae4ef35 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0)))
    :pattern ((ApplyTT Tm_abs_c73611edb3be9bd898a0acfddae4ef35 @x0))
    :qid interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
  :named interpretation_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
; interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x1 @x2) @x0))
    :qid interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
  :named interpretation_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
; interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.union @x1 @x2 @x3)))))
    :pattern ((ApplyTT (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
  :named interpretation_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
; interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x0 @x2)))
    :pattern ((ApplyTT (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
  :named interpretation_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
; interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x1) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.nat
       (FStar.List.Tot.Base.length U_zero @x1 (FStar.FiniteSet.Base.set_as_list @x1 @x0))
       (FStar.FiniteSet.Base.cardinality @x1 @x0))))
    :pattern ((ApplyTT (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x1) @x0))
    :qid interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
  :named interpretation_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
; interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x1) @x0))
    :qid interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
  :named interpretation_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
; interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,21-299,41); use=FStar.FiniteSet.Base.fsti(298,21-299,41)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0)))
    :pattern ((ApplyTT Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 @x0))
    :qid interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
  :named interpretation_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
; interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x1) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x1) @x0))
    :qid interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
  :named interpretation_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
; interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ded3021ca860463767f9f68f262fc957 @x0)
     (Prims.l_Forall U_zero @x0 (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0)))
    :pattern ((ApplyTT Tm_abs_ded3021ca860463767f9f68f262fc957 @x0))
    :qid interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957))
  :named interpretation_Tm_abs_ded3021ca860463767f9f68f262fc957))
; interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x1) @x0)
     (Prims.b2t
      (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.emptyset @x1)))))
    :pattern ((ApplyTT (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x1) @x0))
    :qid interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
  :named interpretation_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
; interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x3) @x0)
     (Prims.l_or
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x2)))
      (Prims.b2t (Prims.op_Negation (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
  :named interpretation_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
; interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x2))
      (Prims.b2t
       (Prims.op_Negation
        (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.difference @x1 @x3 @x2))))))
    :pattern ((ApplyTT (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424))
  :named interpretation_Tm_abs_eb3abe62f6106a97cb693a786161b424))
; interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x1) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x1)
      (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x1) @x0))
    :qid interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
  :named interpretation_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
; interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 (FStar.FiniteSet.Base.insert @x1 @x2 @x3)))
      (Prims.l_or (Prims.eq2 U_zero @x1 @x0 @x2) (Prims.b2t (FStar.FiniteSet.Base.mem @x1 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
  :named interpretation_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
; interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,21-225,34); use=FStar.FiniteSet.Base.fsti(224,21-225,34)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_f4379628b4e198c8b212959e7974b1e7 @x0)
     (Prims.l_Forall
      U_zero
      (FStar.FiniteSet.Base.set @x0)
      (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0)))
    :pattern ((ApplyTT Tm_abs_f4379628b4e198c8b212959e7974b1e7 @x0))
    :qid interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
  :named interpretation_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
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
; kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,25-175,30); use=FStar.FiniteSet.Base.fsti(175,21-175,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
  :named kinding_Tm_arrow_02e66b651ee6f98be8e6f33408e7630d))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
   ;; def=FStar.FiniteSet.Base.fsti(215,2-216,22); use=FStar.FiniteSet.Base.fsti(215,2-216,22)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)) (HasType @x2 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(216,4-216,22); use=FStar.FiniteSet.Base.fsti(216,4-216,22)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x2 @x1))
     :qid l_quant_interp_0343cda32bd42dfcc8e17714b83f3717)))
  :named l_quant_interp_0343cda32bd42dfcc8e17714b83f3717))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b0c50d6719d1f2428a13f588d8825914))
   ;; def=FStar.FiniteSet.Base.fsti(402,2-403,99); use=FStar.FiniteSet.Base.fsti(402,2-403,99)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(403,4-403,99); use=FStar.FiniteSet.Base.fsti(403,4-403,99)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(403,4-403,18); use=FStar.FiniteSet.Base.fsti(403,4-403,18)
        (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
          (or
           (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
           (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_14a4f2dd780f01076459afa76216f1a1.1))))
     :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
     :qid l_quant_interp_14a4f2dd780f01076459afa76216f1a1)))
  :named l_quant_interp_14a4f2dd780f01076459afa76216f1a1))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
   ;; def=FStar.FiniteSet.Base.fsti(416,2-417,46); use=FStar.FiniteSet.Base.fsti(416,2-417,46)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(417,4-417,46); use=FStar.FiniteSet.Base.fsti(417,4-417,46)
      (=
       (FStar.List.Tot.Base.length U_zero @x0 (FStar.FiniteSet.Base.set_as_list @x0 @x1))
       (FStar.FiniteSet.Base.cardinality @x0 @x1)))
     :pattern
      ((FStar.List.Tot.Base.length.fuel_instrumented
        ZFuel
        U_zero
        @x0
        (FStar.FiniteSet.Base.set_as_list @x0 @x1)))
     :qid l_quant_interp_1b2e264952451468f3b4a97a12e424b5)))
  :named l_quant_interp_1b2e264952451468f3b4a97a12e424b5))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_05821454cc07a24e57af36af72bac3a0))
   ;; def=FStar.FiniteSet.Base.fsti(191,2-191,97); use=FStar.FiniteSet.Base.fsti(191,2-191,97)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(191,66-191,97); use=FStar.FiniteSet.Base.fsti(191,66-191,97)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(191,66-191,85); use=FStar.FiniteSet.Base.fsti(191,66-191,85)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
       ;; def=FStar.FiniteSet.Base.fsti(191,91-191,97); use=FStar.FiniteSet.Base.fsti(191,91-191,97)
       (= @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x2 (FStar.FiniteSet.Base.singleton @x0 @x1)))
     :qid l_quant_interp_257131be6c25f195102f3b53a86ff3c1)))
  :named l_quant_interp_257131be6c25f195102f3b53a86ff3c1))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
   ;; def=FStar.FiniteSet.Base.fsti(334,2-335,98); use=FStar.FiniteSet.Base.fsti(334,2-335,98)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(335,4-335,98); use=FStar.FiniteSet.Base.fsti(335,4-335,98)
      (=
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
       (Prims.op_Addition
        (FStar.FiniteSet.Base.cardinality @x0 @x1)
        (FStar.FiniteSet.Base.cardinality @x0 @x2))))
     :pattern
      ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_2861009bee7ddc7ce9523bd73c077470)))
  :named l_quant_interp_2861009bee7ddc7ce9523bd73c077470))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Exists U_zero @x0 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1)))
     ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
     (exists ((@x2 Term))
      (! (and
        (HasType @x2 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
       :qid l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e.1)))
    :pattern ((Valid (Prims.l_Exists U_zero @x0 (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1))))
    :qid l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e))
  :named l_quant_interp_2bbaacda35cb408dbde7bff4ad0d5e9e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9a9925111eded2d594b8061e052188a0))
   ;; def=FStar.FiniteSet.Base.fsti(365,2-367,89); use=FStar.FiniteSet.Base.fsti(365,2-367,89)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(366,6-367,89); use=FStar.FiniteSet.Base.fsti(366,6-367,89)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(366,6-366,132); use=FStar.FiniteSet.Base.fsti(366,6-366,132)
       (=
        (Prims.op_Addition
         (Prims.op_Addition
          (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
          (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x2 @x1)))
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(367,7-367,89); use=FStar.FiniteSet.Base.fsti(367,7-367,89)
       (=
        (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2))
        (Prims.op_Subtraction
         (FStar.FiniteSet.Base.cardinality @x0 @x1)
         (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
     :qid l_quant_interp_2c7a17f96a005ac819149aab6a30ef79)))
  :named l_quant_interp_2c7a17f96a005ac819149aab6a30ef79))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
   ;; def=FStar.FiniteSet.Base.fsti(393,2-394,28); use=FStar.FiniteSet.Base.fsti(393,2-394,28)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(394,4-394,15); use=FStar.FiniteSet.Base.fsti(394,4-394,15)
        (FStar.FiniteSet.Base.equal @x0 @x1 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(394,20-394,28); use=FStar.FiniteSet.Base.fsti(394,20-394,28)
      (= @x1 @x2))
     :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
     :qid l_quant_interp_2cfe73bfb2446a5dc80f833eadae07ea)))
  :named l_quant_interp_2cfe73bfb2446a5dc80f833eadae07ea))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
   ;; def=FStar.FiniteSet.Base.fsti(184,2-184,70); use=FStar.FiniteSet.Base.fsti(184,2-184,70)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(184,51-184,70); use=FStar.FiniteSet.Base.fsti(184,51-184,70)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.singleton @x0 @x1))))
     :pattern ((FStar.FiniteSet.Base.singleton @x0 @x1))
     :qid l_quant_interp_30794e6397dcfc44a9394776c28c62ed)))
  :named l_quant_interp_30794e6397dcfc44a9394776c28c62ed))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_1c8efbf7de1b13da0242e727bba831be))
   ;; def=FStar.FiniteSet.Base.fsti(352,2-353,47); use=FStar.FiniteSet.Base.fsti(352,2-353,47)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(353,4-353,12); use=FStar.FiniteSet.Base.fsti(353,4-353,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
      (not
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))))
     :pattern ((FStar.FiniteSet.Base.difference @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x2))
     :qid l_quant_interp_4a0f12c27d6a23525b55965f3b5635cb)))
  :named l_quant_interp_4a0f12c27d6a23525b55965f3b5635cb))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_002d73c928634d063f5655cba73a1565))
   ;; def=FStar.FiniteSet.Base.fsti(408,2-409,49); use=FStar.FiniteSet.Base.fsti(408,2-409,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(409,4-409,18); use=FStar.FiniteSet.Base.fsti(409,4-409,18)
       (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (BoxBool true)))
      ;; def=FStar.FiniteSet.Base.fsti(409,23-409,49); use=FStar.FiniteSet.Base.fsti(409,23-409,49)
      (= (FStar.FiniteSet.Base.insert @x0 @x1 (FStar.FiniteSet.Base.remove @x0 @x1 @x2)) @x2))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x1 (FStar.FiniteSet.Base.remove @x0 @x1 @x2)))
     :qid l_quant_interp_4fb9201b5f74ea1c52b5a3bead127c09)))
  :named l_quant_interp_4fb9201b5f74ea1c52b5a3bead127c09))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
   ;; def=FStar.FiniteSet.Base.fsti(289,2-290,56); use=FStar.FiniteSet.Base.fsti(289,2-290,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(290,4-290,56); use=FStar.FiniteSet.Base.fsti(290,4-290,56)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(290,4-290,30); use=FStar.FiniteSet.Base.fsti(290,4-290,30)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(290,36-290,56); use=FStar.FiniteSet.Base.fsti(290,36-290,56)
       (and
        ;; def=FStar.FiniteSet.Base.fsti(290,36-290,44); use=FStar.FiniteSet.Base.fsti(290,36-290,44)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(290,48-290,56); use=FStar.FiniteSet.Base.fsti(290,48-290,56)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_53bf9f88a1efadba6691da4e2aeda105)))
  :named l_quant_interp_53bf9f88a1efadba6691da4e2aeda105))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
   ;; def=FStar.FiniteSet.Base.fsti(316,2-317,62); use=FStar.FiniteSet.Base.fsti(316,2-317,62)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(317,4-317,62); use=FStar.FiniteSet.Base.fsti(317,4-317,62)
      (=
       (FStar.FiniteSet.Base.intersection @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) @x2)
       (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :pattern
      ((FStar.FiniteSet.Base.intersection @x0 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) @x2))
     :qid l_quant_interp_598348ac1b29e653a5f11e027abf25d6)))
  :named l_quant_interp_598348ac1b29e653a5f11e027abf25d6))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
   ;; def=FStar.FiniteSet.Base.fsti(260,2-261,36); use=FStar.FiniteSet.Base.fsti(260,2-261,36)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(261,4-261,12); use=FStar.FiniteSet.Base.fsti(261,4-261,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(261,17-261,36); use=FStar.FiniteSet.Base.fsti(261,17-261,36)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2))))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
     :qid l_quant_interp_5c4c8f4e8574ee001cf8fcbe9e8c1cb7)))
  :named l_quant_interp_5c4c8f4e8574ee001cf8fcbe9e8c1cb7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
   ;; def=FStar.FiniteSet.Base.fsti(269,2-270,36); use=FStar.FiniteSet.Base.fsti(269,2-270,36)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(270,4-270,12); use=FStar.FiniteSet.Base.fsti(270,4-270,12)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(270,17-270,36); use=FStar.FiniteSet.Base.fsti(270,17-270,36)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2))))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.mem @x0 @x3 @x2))
     :qid l_quant_interp_608a4b22bd6700aa5245849dba0af100)))
  :named l_quant_interp_608a4b22bd6700aa5245849dba0af100))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_35c28690bc18e850364e9a7409b15ae0))
   ;; def=FStar.FiniteSet.Base.fsti(166,2-166,81); use=FStar.FiniteSet.Base.fsti(166,2-166,81)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.emptyset @x0)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 (FStar.FiniteSet.Base.emptyset @x0)))
     :qid l_quant_interp_6755ee1a8a7f8853f743cd33f3a01b55)))
  :named l_quant_interp_6755ee1a8a7f8853f743cd33f3a01b55))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_0209af1c58be300a103c619a6669bbe8))
   ;; def=FStar.FiniteSet.Base.fsti(175,2-177,52); use=FStar.FiniteSet.Base.fsti(175,2-177,52)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(176,6-177,52); use=FStar.FiniteSet.Base.fsti(176,6-177,52)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(176,6-176,44); use=FStar.FiniteSet.Base.fsti(176,6-176,44)
       (iff
        ;; def=FStar.FiniteSet.Base.fsti(176,7-176,24); use=FStar.FiniteSet.Base.fsti(176,7-176,24)
        (= (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 0))
        ;; def=FStar.FiniteSet.Base.fsti(176,30-176,43); use=FStar.FiniteSet.Base.fsti(176,30-176,43)
        (= @x1 (FStar.FiniteSet.Base.emptyset @x0)))
       ;; def=FStar.FiniteSet.Base.fsti(177,7-177,52); use=FStar.FiniteSet.Base.fsti(177,7-177,52)
       (iff
        ;; def=FStar.FiniteSet.Base.fsti(177,8-177,26); use=FStar.FiniteSet.Base.fsti(177,8-177,26)
        (not (= (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 0)))
        ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
        (exists ((@x2 Term))
         (! (and
           (HasType @x2 @x0)
           ;; def=FStar.FiniteSet.Base.fsti(177,43-177,50); use=FStar.FiniteSet.Base.fsti(177,43-177,50)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
          :qid l_quant_interp_802a27b2f5e58314c01787e58e1ab67a.1)))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 @x1))
     :qid l_quant_interp_802a27b2f5e58314c01787e58e1ab67a)))
  :named l_quant_interp_802a27b2f5e58314c01787e58e1ab67a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2b732e474d0be9bfabae7af392d527b9))
   ;; def=FStar.FiniteSet.Base.fsti(384,2-385,86); use=FStar.FiniteSet.Base.fsti(384,2-385,86)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(385,4-385,86); use=FStar.FiniteSet.Base.fsti(385,4-385,86)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(385,4-385,15); use=FStar.FiniteSet.Base.fsti(385,4-385,15)
        (FStar.FiniteSet.Base.equal @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
          (iff
           ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
           ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_838da3d725aa7ee73f5e951236865223.1))))
     :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
     :qid l_quant_interp_838da3d725aa7ee73f5e951236865223)))
  :named l_quant_interp_838da3d725aa7ee73f5e951236865223))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
   ;; def=FStar.FiniteSet.Base.fsti(298,2-299,41); use=FStar.FiniteSet.Base.fsti(298,2-299,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(299,4-299,41); use=FStar.FiniteSet.Base.fsti(299,4-299,41)
      (=
       (FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2)
       (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.union @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2))
     :qid l_quant_interp_84989b78090afee84fe78ef0d456aeb3)))
  :named l_quant_interp_84989b78090afee84fe78ef0d456aeb3))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_4b9cb388d2197913b463b889e06d4be8))
   ;; def=FStar.FiniteSet.Base.fsti(242,2-243,66); use=FStar.FiniteSet.Base.fsti(242,2-243,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1))))
      ;; def=FStar.FiniteSet.Base.fsti(243,22-243,66); use=FStar.FiniteSet.Base.fsti(243,22-243,66)
      (=
       (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
       (Prims.op_Addition (FStar.FiniteSet.Base.cardinality @x0 @x1) (BoxInt 1))))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_8fc0fcbd8f5ae9f9d6385011a323af20)))
  :named l_quant_interp_8fc0fcbd8f5ae9f9d6385011a323af20))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_a8ceb1e4480f23925305c6501a006416))
   ;; def=FStar.FiniteSet.Base.fsti(412,2-413,50); use=FStar.FiniteSet.Base.fsti(412,2-413,50)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(413,4-413,19); use=FStar.FiniteSet.Base.fsti(413,4-413,19)
       (= (FStar.FiniteSet.Base.mem @x0 @x1 @x2) (BoxBool false)))
      ;; def=FStar.FiniteSet.Base.fsti(413,24-413,50); use=FStar.FiniteSet.Base.fsti(413,24-413,50)
      (= (FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)) @x2))
     :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 (FStar.FiniteSet.Base.insert @x0 @x1 @x2)))
     :qid l_quant_interp_958d8ae5c245a36a3e450e4f470ceb49)))
  :named l_quant_interp_958d8ae5c245a36a3e450e4f470ceb49))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
   ;; def=FStar.FiniteSet.Base.fsti(251,2-252,49); use=FStar.FiniteSet.Base.fsti(251,2-252,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(252,4-252,49); use=FStar.FiniteSet.Base.fsti(252,4-252,49)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(252,4-252,23); use=FStar.FiniteSet.Base.fsti(252,4-252,23)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(252,29-252,49); use=FStar.FiniteSet.Base.fsti(252,29-252,49)
       (or
        ;; def=FStar.FiniteSet.Base.fsti(252,29-252,37); use=FStar.FiniteSet.Base.fsti(252,29-252,37)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        ;; def=FStar.FiniteSet.Base.fsti(252,41-252,49); use=FStar.FiniteSet.Base.fsti(252,41-252,49)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :qid l_quant_interp_a9800bec51f3d1d750c19d27cdcc966e)))
  :named l_quant_interp_a9800bec51f3d1d750c19d27cdcc966e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ded3021ca860463767f9f68f262fc957))
   ;; def=FStar.FiniteSet.Base.fsti(198,2-198,94); use=FStar.FiniteSet.Base.fsti(198,2-198,94)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(198,65-198,94); use=FStar.FiniteSet.Base.fsti(198,65-198,94)
      (= (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.singleton @x0 @x1)) (BoxInt 1)))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.singleton @x0 @x1)))
     :qid l_quant_interp_aca73c3fd3416cb6127697d980cd3b3e)))
  :named l_quant_interp_aca73c3fd3416cb6127697d980cd3b3e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(385,63-385,85); use=FStar.FiniteSet.Base.fsti(385,63-385,85)
        (iff
         ;; def=FStar.FiniteSet.Base.fsti(385,63-385,71); use=FStar.FiniteSet.Base.fsti(385,63-385,71)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         ;; def=FStar.FiniteSet.Base.fsti(385,77-385,85); use=FStar.FiniteSet.Base.fsti(385,77-385,85)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_af639a9aa63692ba60808751b0259c9c.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2))))
    :qid l_quant_interp_af639a9aa63692ba60808751b0259c9c))
  :named l_quant_interp_af639a9aa63692ba60808751b0259c9c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_6a8a5bdc854457badf1a968c870b7442))
   ;; def=FStar.FiniteSet.Base.fsti(375,2-376,86); use=FStar.FiniteSet.Base.fsti(375,2-376,86)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(376,4-376,86); use=FStar.FiniteSet.Base.fsti(376,4-376,86)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(376,4-376,16); use=FStar.FiniteSet.Base.fsti(376,4-376,16)
        (FStar.FiniteSet.Base.subset @x0 @x1 @x2))
       ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 @x0)
           ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
           (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
          ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
          (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
         :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
         :qid l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe.1))))
     :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
     :qid l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe)))
  :named l_quant_interp_b1b0ef313eca7cc7c9722786e03c33fe))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_f4379628b4e198c8b212959e7974b1e7))
   ;; def=FStar.FiniteSet.Base.fsti(224,2-225,34); use=FStar.FiniteSet.Base.fsti(224,2-225,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(225,4-225,11); use=FStar.FiniteSet.Base.fsti(225,4-225,11)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(225,16-225,34); use=FStar.FiniteSet.Base.fsti(225,16-225,34)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))))
     :pattern ((FStar.FiniteSet.Base.insert @x0 @x2 @x1) (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
     :qid l_quant_interp_c0b478898765393731c7d79e4d5017c0)))
  :named l_quant_interp_c0b478898765393731c7d79e4d5017c0))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
   ;; def=FStar.FiniteSet.Base.fsti(325,2-326,62); use=FStar.FiniteSet.Base.fsti(325,2-326,62)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(326,4-326,62); use=FStar.FiniteSet.Base.fsti(326,4-326,62)
      (=
       (FStar.FiniteSet.Base.intersection @x0 @x1 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
       (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :pattern
      ((FStar.FiniteSet.Base.intersection @x0 @x1 (FStar.FiniteSet.Base.intersection @x0 @x1 @x2)))
     :qid l_quant_interp_c2a1e262f8330a6354ab328706278f01)))
  :named l_quant_interp_c2a1e262f8330a6354ab328706278f01))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_2226c2b9d8afa24bce571d7925345c66))
   ;; def=FStar.FiniteSet.Base.fsti(233,2-234,56); use=FStar.FiniteSet.Base.fsti(233,2-234,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       ;; def=FStar.FiniteSet.Base.fsti(234,4-234,11); use=FStar.FiniteSet.Base.fsti(234,4-234,11)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x2 @x1)))
      ;; def=FStar.FiniteSet.Base.fsti(234,16-234,56); use=FStar.FiniteSet.Base.fsti(234,16-234,56)
      (=
       (FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1))
       (FStar.FiniteSet.Base.cardinality @x0 @x1)))
     :pattern ((FStar.FiniteSet.Base.cardinality @x0 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_c2f1aec8e45bc2945522fa738d022b9a)))
  :named l_quant_interp_c2f1aec8e45bc2945522fa738d022b9a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_25387e48948dfea511a0a1db4d011337))
   ;; def=FStar.FiniteSet.Base.fsti(206,2-207,45); use=FStar.FiniteSet.Base.fsti(206,2-207,45)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(207,4-207,45); use=FStar.FiniteSet.Base.fsti(207,4-207,45)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(207,4-207,22); use=FStar.FiniteSet.Base.fsti(207,4-207,22)
       (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
       ;; def=FStar.FiniteSet.Base.fsti(207,28-207,45); use=FStar.FiniteSet.Base.fsti(207,28-207,45)
       (or
        ;; def=FStar.FiniteSet.Base.fsti(207,28-207,34); use=FStar.FiniteSet.Base.fsti(207,28-207,34)
        (= @x3 @x2)
        ;; def=FStar.FiniteSet.Base.fsti(207,38-207,45); use=FStar.FiniteSet.Base.fsti(207,38-207,45)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.insert @x0 @x2 @x1)))
     :qid l_quant_interp_d53fc26901fa031d2d82e46853c4cc0c)))
  :named l_quant_interp_d53fc26901fa031d2d82e46853c4cc0c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
   ;; def=FStar.FiniteSet.Base.fsti(307,2-308,41); use=FStar.FiniteSet.Base.fsti(307,2-308,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
      ;; def=FStar.FiniteSet.Base.fsti(308,4-308,41); use=FStar.FiniteSet.Base.fsti(308,4-308,41)
      (=
       (FStar.FiniteSet.Base.union @x0 @x1 (FStar.FiniteSet.Base.union @x0 @x1 @x2))
       (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 (FStar.FiniteSet.Base.union @x0 @x1 @x2)))
     :qid l_quant_interp_d724e9f732620a27d498959d578a7f08)))
  :named l_quant_interp_d724e9f732620a27d498959d578a7f08))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_614899ea70c63f281968c3ef3775e082))
   ;; def=FStar.FiniteSet.Base.fsti(343,2-344,60); use=FStar.FiniteSet.Base.fsti(343,2-344,60)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       (HasType @x3 @x0))
      ;; def=FStar.FiniteSet.Base.fsti(344,4-344,60); use=FStar.FiniteSet.Base.fsti(344,4-344,60)
      (iff
       ;; def=FStar.FiniteSet.Base.fsti(344,4-344,28); use=FStar.FiniteSet.Base.fsti(344,4-344,28)
       (BoxBool_proj_0
        (FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
       ;; def=FStar.FiniteSet.Base.fsti(344,34-344,60); use=FStar.FiniteSet.Base.fsti(344,34-344,60)
       (and
        ;; def=FStar.FiniteSet.Base.fsti(344,34-344,42); use=FStar.FiniteSet.Base.fsti(344,34-344,42)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1))
        (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2))))))
     :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 (FStar.FiniteSet.Base.difference @x0 @x1 @x2)))
     :qid l_quant_interp_de1a9cd0b3f101d3adcb7a1b78aa8ba1)))
  :named l_quant_interp_de1a9cd0b3f101d3adcb7a1b78aa8ba1))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (iff
   (Valid (Prims.l_Forall (U_succ U_zero) Prims.eqtype Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
   ;; def=FStar.FiniteSet.Base.fsti(280,2-281,93); use=FStar.FiniteSet.Base.fsti(280,2-281,93)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.FiniteSet.Base.set @x0))
       (HasType @x2 (FStar.FiniteSet.Base.set @x0))
       ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(281,4-281,18); use=FStar.FiniteSet.Base.fsti(281,4-281,18)
        (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2)))
      ;; def=FStar.FiniteSet.Base.fsti(281,23-281,93); use=FStar.FiniteSet.Base.fsti(281,23-281,93)
      (and
       ;; def=FStar.FiniteSet.Base.fsti(281,23-281,56); use=FStar.FiniteSet.Base.fsti(281,23-281,56)
       (= (FStar.FiniteSet.Base.difference @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x1) @x2)
       ;; def=FStar.FiniteSet.Base.fsti(281,60-281,93); use=FStar.FiniteSet.Base.fsti(281,60-281,93)
       (= (FStar.FiniteSet.Base.difference @x0 (FStar.FiniteSet.Base.union @x0 @x1 @x2) @x2) @x1)))
     :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2))
     :qid l_quant_interp_ec1fc04747b34c4b12129ff47308bfd4)))
  :named l_quant_interp_ec1fc04747b34c4b12129ff47308bfd4))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x0)
        ;; def=FStar.FiniteSet.Base.fsti(403,66-403,98); use=FStar.FiniteSet.Base.fsti(403,66-403,98)
        (or
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
         (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_f1d369053974c3ba343add6f6c503522.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2))))
    :qid l_quant_interp_f1d369053974c3ba343add6f6c503522))
  :named l_quant_interp_f1d369053974c3ba343add6f6c503522))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2)))
     ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.FiniteSet.Base.fsti(376,64-376,72); use=FStar.FiniteSet.Base.fsti(376,64-376,72)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x1)))
        ;; def=FStar.FiniteSet.Base.fsti(376,77-376,85); use=FStar.FiniteSet.Base.fsti(376,77-376,85)
        (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x0 @x3 @x2)))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x1))
       :pattern ((FStar.FiniteSet.Base.mem @x0 @x3 @x2))
       :qid l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2))))
    :qid l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89))
  :named l_quant_interp_f5a6f699db58c8bb5f00491be3a6fa89))
;;; Fact-ids: Name FStar.Real.op_Greater_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(42,7-42,9); use=FStar.Real.fsti(42,7-42,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Greater_Equals_Dot @x0 @x1))
     (>= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Equals_Dot))
  :named primitive_FStar.Real.op_Greater_Equals_Dot))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fsti(63,9-63,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.FiniteSet.Base.fsti(63,21-63,41); use=FStar.FiniteSet.Base.fsti(63,21-63,41)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.list_nonrepeating @x2 @x1))
      ;; def=FStar.FiniteSet.Base.fsti(63,45-63,79); use=FStar.FiniteSet.Base.fsti(63,45-63,79)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x2)
         ;; def=FStar.FiniteSet.Base.fsti(63,56-63,78); use=FStar.FiniteSet.Base.fsti(63,56-63,78)
         (= (FStar.List.Tot.Base.mem @x2 @x4 @x1) (FStar.FiniteSet.Base.mem @x2 @x4 @x3)))
        :qid refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named refinement_interpretation_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(140,9-140,24); use=FStar.FiniteSet.Base.fsti(140,9-140,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.FiniteSet.Base.fsti(140,15-140,22); use=FStar.FiniteSet.Base.fsti(140,15-140,22)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
  :named refinement_interpretation_Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
; refinement_interpretation
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(139,24-139,53); use=FStar.FiniteSet.Base.fsti(139,24-139,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.FiniteSet.Base.set @x2))
      ;; def=FStar.FiniteSet.Base.fsti(139,34-139,51); use=FStar.FiniteSet.Base.fsti(139,34-139,51)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 @x2)
         ;; def=FStar.FiniteSet.Base.fsti(139,44-139,51); use=FStar.FiniteSet.Base.fsti(139,44-139,51)
         (BoxBool_proj_0 (FStar.FiniteSet.Base.mem @x2 @x3 @x1)))
        :qid refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x2)))
    :qid refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named refinement_interpretation_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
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
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(82,11-82,32); use=Pulse.Lib.RWLock.fst(82,11-82,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=Pulse.Lib.RWLock.fst(82,20-82,30); use=Pulse.Lib.RWLock.fst(82,20-82,30)
      (Valid
       ;; def=Pulse.Lib.RWLock.fst(82,20-82,30); use=Pulse.Lib.RWLock.fst(82,20-82,30)
       (FStar.Real.op_Greater_Equals_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
    :qid refinement_interpretation_Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
  :named refinement_interpretation_Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(63,9-63,81); use=FStar.FiniteSet.Base.fsti(63,9-63,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
  :named refinement_kinding_Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(140,9-140,24); use=FStar.FiniteSet.Base.fsti(140,9-140,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
  :named refinement_kinding_Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484))
; refinement kinding
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(139,24-139,53); use=FStar.FiniteSet.Base.fsti(139,24-139,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
  :named refinement_kinding_Tm_refine_c98c0277ea9580c9477053bc040aab5f))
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
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fbb219a6e7fc591c4f1b31a00c462bc3))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Prims.list U_zero @x1)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
  :named token_correspondence_FStar.FiniteSet.Base.list_nonrepeating.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.all_finite_set_facts; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(424,4-424,24); use=FStar.FiniteSet.Base.fsti(424,4-424,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.all_finite_set_facts @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.all_finite_set_facts @u0))
    :qid typing_FStar.FiniteSet.Base.all_finite_set_facts))
  :named typing_FStar.FiniteSet.Base.all_finite_set_facts))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.cardinality; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(69,4-69,15); use=FStar.FiniteSet.Base.fsti(69,4-69,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.cardinality @x0 @x1) Prims.nat))
    :pattern ((FStar.FiniteSet.Base.cardinality @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.cardinality))
  :named typing_FStar.FiniteSet.Base.cardinality))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.choose; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(139,4-139,10); use=FStar.FiniteSet.Base.fsti(139,4-139,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_c98c0277ea9580c9477053bc040aab5f @x0)))
     (HasType
      (FStar.FiniteSet.Base.choose @x0 @x1)
      (Tm_refine_5d581516b4c55c1e5f9ecb1b893c5484 @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.choose @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.choose))
  :named typing_FStar.FiniteSet.Base.choose))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(111,4-111,14); use=FStar.FiniteSet.Base.fsti(111,4-111,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.difference @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.difference @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.difference))
  :named typing_FStar.FiniteSet.Base.difference))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(364,4-364,31); use=FStar.FiniteSet.Base.fsti(364,4-364,31)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.difference_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(342,4-342,28); use=FStar.FiniteSet.Base.fsti(342,4-342,28)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_contains_fact))
  :named typing_FStar.FiniteSet.Base.difference_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(351,4-351,34); use=FStar.FiniteSet.Base.fsti(351,4-351,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.difference_doesnt_include_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.difference_doesnt_include_fact @u0))
    :qid typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
  :named typing_FStar.FiniteSet.Base.difference_doesnt_include_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(132,4-132,12); use=FStar.FiniteSet.Base.fsti(132,4-132,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.disjoint @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.disjoint @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.disjoint))
  :named typing_FStar.FiniteSet.Base.disjoint))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(401,4-401,17); use=FStar.FiniteSet.Base.fsti(401,4-401,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.disjoint_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.disjoint_fact @u0))
    :qid typing_FStar.FiniteSet.Base.disjoint_fact))
  :named typing_FStar.FiniteSet.Base.disjoint_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(165,4-165,39); use=FStar.FiniteSet.Base.fsti(165,4-165,39)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.empty_set_contains_no_elements_fact @u0))
    :qid typing_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
  :named typing_FStar.FiniteSet.Base.empty_set_contains_no_elements_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.emptyset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(76,4-76,12); use=FStar.FiniteSet.Base.fsti(76,4-76,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (FStar.FiniteSet.Base.emptyset @x0) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.emptyset @x0))
    :qid typing_FStar.FiniteSet.Base.emptyset))
  :named typing_FStar.FiniteSet.Base.emptyset))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.equal; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(125,4-125,9); use=FStar.FiniteSet.Base.fsti(125,4-125,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.equal @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.equal))
  :named typing_FStar.FiniteSet.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(392,4-392,29); use=FStar.FiniteSet.Base.fsti(392,4-392,29)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.equal_extensionality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.equal_extensionality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.equal_extensionality_fact))
  :named typing_FStar.FiniteSet.Base.equal_extensionality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(383,4-383,14); use=FStar.FiniteSet.Base.fsti(383,4-383,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.equal_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.equal_fact @u0))
    :qid typing_FStar.FiniteSet.Base.equal_fact))
  :named typing_FStar.FiniteSet.Base.equal_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(83,4-83,10); use=FStar.FiniteSet.Base.fsti(83,4-83,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.insert @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.insert @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.insert))
  :named typing_FStar.FiniteSet.Base.insert))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(214,4-214,33); use=FStar.FiniteSet.Base.fsti(214,4-214,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(223,4-223,24); use=FStar.FiniteSet.Base.fsti(223,4-223,24)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_contains_fact))
  :named typing_FStar.FiniteSet.Base.insert_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(205,4-205,15); use=FStar.FiniteSet.Base.fsti(205,4-205,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_fact))
  :named typing_FStar.FiniteSet.Base.insert_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(232,4-232,34); use=FStar.FiniteSet.Base.fsti(232,4-232,34)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_member_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_member_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_member_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(241,4-241,37); use=FStar.FiniteSet.Base.fsti(241,4-241,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_nonmember_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.insert_nonmember_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(407,4-407,22); use=FStar.FiniteSet.Base.fsti(407,4-407,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.insert_remove_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.insert_remove_fact @u0))
    :qid typing_FStar.FiniteSet.Base.insert_remove_fact))
  :named typing_FStar.FiniteSet.Base.insert_remove_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(104,4-104,16); use=FStar.FiniteSet.Base.fsti(104,4-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.intersection @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.intersection @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.intersection))
  :named typing_FStar.FiniteSet.Base.intersection))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(333,4-333,33); use=FStar.FiniteSet.Base.fsti(333,4-333,33)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.intersection_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(288,4-288,30); use=FStar.FiniteSet.Base.fsti(288,4-288,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_contains_fact))
  :named typing_FStar.FiniteSet.Base.intersection_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(324,4-324,37); use=FStar.FiniteSet.Base.fsti(324,4-324,37)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_left_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(315,4-315,38); use=FStar.FiniteSet.Base.fsti(315,4-315,38)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.intersection_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.intersection_idempotent_right_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(174,4-174,20); use=FStar.FiniteSet.Base.fsti(174,4-174,20)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.length_zero_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.length_zero_fact @u0))
    :qid typing_FStar.FiniteSet.Base.length_zero_fact))
  :named typing_FStar.FiniteSet.Base.length_zero_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.list_nonrepeating; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(57,8-57,25); use=FStar.FiniteSet.Base.fsti(57,8-57,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Prims.list U_zero @x0)))
     (HasType (FStar.FiniteSet.Base.list_nonrepeating @x0 @x1) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.list_nonrepeating @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.list_nonrepeating))
  :named typing_FStar.FiniteSet.Base.list_nonrepeating))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.mem; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(52,4-52,7); use=FStar.FiniteSet.Base.fsti(52,4-52,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.FiniteSet.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.mem))
  :named typing_FStar.FiniteSet.Base.mem))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.remove; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(144,4-144,10); use=FStar.FiniteSet.Base.fsti(144,4-144,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.remove @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.remove @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.remove))
  :named typing_FStar.FiniteSet.Base.remove))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(411,4-411,22); use=FStar.FiniteSet.Base.fsti(411,4-411,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.remove_insert_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.remove_insert_fact @u0))
    :qid typing_FStar.FiniteSet.Base.remove_insert_fact))
  :named typing_FStar.FiniteSet.Base.remove_insert_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.set; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(42,4-42,7); use=FStar.FiniteSet.Base.fsti(42,4-42,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.FiniteSet.Base.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.FiniteSet.Base.set @x0))
    :qid typing_FStar.FiniteSet.Base.set))
  :named typing_FStar.FiniteSet.Base.set))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(62,4-62,15); use=FStar.FiniteSet.Base.fsti(62,4-62,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.FiniteSet.Base.set @x0)))
     (HasType
      (FStar.FiniteSet.Base.set_as_list @x0 @x1)
      (Tm_refine_2dd454cc6125a2d194c6f1e86fd520d3 @x0 @x1)))
    :pattern ((FStar.FiniteSet.Base.set_as_list @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.set_as_list))
  :named typing_FStar.FiniteSet.Base.set_as_list))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(415,4-415,32); use=FStar.FiniteSet.Base.fsti(415,4-415,32)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.set_as_list_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.set_as_list_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(90,4-90,13); use=FStar.FiniteSet.Base.fsti(90,4-90,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (HasType (FStar.FiniteSet.Base.singleton @x0 @x1) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.singleton @x0 @x1))
    :qid typing_FStar.FiniteSet.Base.singleton))
  :named typing_FStar.FiniteSet.Base.singleton))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(197,4-197,30); use=FStar.FiniteSet.Base.fsti(197,4-197,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_cardinality_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_cardinality_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
  :named typing_FStar.FiniteSet.Base.singleton_cardinality_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(183,4-183,36); use=FStar.FiniteSet.Base.fsti(183,4-183,36)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(190,4-190,27); use=FStar.FiniteSet.Base.fsti(190,4-190,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.singleton_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.singleton_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.singleton_contains_fact))
  :named typing_FStar.FiniteSet.Base.singleton_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.subset; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(118,4-118,10); use=FStar.FiniteSet.Base.fsti(118,4-118,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.subset @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FiniteSet.Base.subset @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.subset))
  :named typing_FStar.FiniteSet.Base.subset))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(374,4-374,15); use=FStar.FiniteSet.Base.fsti(374,4-374,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.subset_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.subset_fact @u0))
    :qid typing_FStar.FiniteSet.Base.subset_fact))
  :named typing_FStar.FiniteSet.Base.subset_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(97,4-97,9); use=FStar.FiniteSet.Base.fsti(97,4-97,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.FiniteSet.Base.set @x0))
      (HasType @x2 (FStar.FiniteSet.Base.set @x0)))
     (HasType (FStar.FiniteSet.Base.union @x0 @x1 @x2) (FStar.FiniteSet.Base.set @x0)))
    :pattern ((FStar.FiniteSet.Base.union @x0 @x1 @x2))
    :qid typing_FStar.FiniteSet.Base.union))
  :named typing_FStar.FiniteSet.Base.union))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(259,4-259,51); use=FStar.FiniteSet.Base.fsti(259,4-259,51)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(268,4-268,52); use=FStar.FiniteSet.Base.fsti(268,4-268,52)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0)
     Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(250,4-250,23); use=FStar.FiniteSet.Base.fsti(250,4-250,23)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_contains_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_contains_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_contains_fact))
  :named typing_FStar.FiniteSet.Base.union_contains_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(306,4-306,30); use=FStar.FiniteSet.Base.fsti(306,4-306,30)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_left_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_left_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_left_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(297,4-297,31); use=FStar.FiniteSet.Base.fsti(297,4-297,31)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_idempotent_right_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_idempotent_right_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
  :named typing_FStar.FiniteSet.Base.union_idempotent_right_fact))
; free var typing
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(279,4-279,26); use=FStar.FiniteSet.Base.fsti(279,4-279,26)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.FiniteSet.Base.union_of_disjoint_fact @u0) Prims.prop)
    :pattern ((FStar.FiniteSet.Base.union_of_disjoint_fact @u0))
    :qid typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
  :named typing_FStar.FiniteSet.Base.union_of_disjoint_fact))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.List.Tot.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.mem))
  :named typing_FStar.List.Tot.Base.mem))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(42,7-42,9); use=FStar.Real.fsti(42,7-42,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Equals_Dot))
  :named typing_FStar.Real.op_Greater_Equals_Dot))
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
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
; free var typing
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! ;; def=Prims.fst(186,11-186,16); use=Prims.fst(186,11-186,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (implies (Valid @x0) (HasType @x1 Prims.prop)))
     (HasType (Prims.l_imp @x0 @x1) Prims.prop))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid typing_Prims.l_imp))
  :named typing_Prims.l_imp))
; free var typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
;;; Fact-ids: Name Pulse.Lib.RWLock.frac; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.frac (Tm_type U_zero)) :named typing_Pulse.Lib.RWLock.frac))
; free var typing
;;; Fact-ids: Name Pulse.Lib.RWLock.index_set; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.index_set (Tm_type U_zero)) :named typing_Pulse.Lib.RWLock.index_set))
; typing_Tm_abs_002d73c928634d063f5655cba73a1565
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_002d73c928634d063f5655cba73a1565 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_002d73c928634d063f5655cba73a1565))
; typing_Tm_abs_0209af1c58be300a103c619a6669bbe8
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_0209af1c58be300a103c619a6669bbe8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_0209af1c58be300a103c619a6669bbe8))
; typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_04a78d7237469b3ebaf82f12e9536c35 @x0))
    :qid typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
  :named typing_Tm_abs_04a78d7237469b3ebaf82f12e9536c35))
; typing_Tm_abs_05821454cc07a24e57af36af72bac3a0
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_05821454cc07a24e57af36af72bac3a0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_05821454cc07a24e57af36af72bac3a0))
; typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_08bd0c776cec09af16e0aaa14997c49c @x0 @x1))
    :qid typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
  :named typing_Tm_abs_08bd0c776cec09af16e0aaa14997c49c))
; typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_0f4a32ad9456ff91123b405452dfaa6a @x0 @x1))
    :qid typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
  :named typing_Tm_abs_0f4a32ad9456ff91123b405452dfaa6a))
; typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_113e3d8e818c62d675e1801f17dddd16 @x0 @x1))
    :qid typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
  :named typing_Tm_abs_113e3d8e818c62d675e1801f17dddd16))
; typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(184,21-184,70); use=FStar.FiniteSet.Base.fsti(184,21-184,70)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_11dd68a27de5bc7921b7688c62ed6181 @x0))
    :qid typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
  :named typing_Tm_abs_11dd68a27de5bc7921b7688c62ed6181))
; typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_140aa27fd3c5a3c22c106691b1f8ae0c))
; typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_15c1e5bd936b90d419abb1ff370598f5 @x0))
    :qid typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
  :named typing_Tm_abs_15c1e5bd936b90d419abb1ff370598f5))
; typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5 @x0 @x1))
    :qid typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
  :named typing_Tm_abs_16cd469b02627e9ccae3b3f60a43dfc5))
; typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_1c8efbf7de1b13da0242e727bba831be Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_1c8efbf7de1b13da0242e727bba831be))
; typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7 @x0))
    :qid typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
  :named typing_Tm_abs_1d4a42710d91034d6fbb3eb5a5a74ec7))
; typing_Tm_abs_1f02c590bfc80868a684ab72753df827
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_1f02c590bfc80868a684ab72753df827 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_1f02c590bfc80868a684ab72753df827 @x0 @x1))
    :qid typing_Tm_abs_1f02c590bfc80868a684ab72753df827))
  :named typing_Tm_abs_1f02c590bfc80868a684ab72753df827))
; typing_Tm_abs_1f3333750372e9eab192f269abe62a4f
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(177,32-177,51); use=FStar.FiniteSet.Base.fsti(177,32-177,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_1f3333750372e9eab192f269abe62a4f @x0 @x1))
    :qid typing_Tm_abs_1f3333750372e9eab192f269abe62a4f))
  :named typing_Tm_abs_1f3333750372e9eab192f269abe62a4f))
; typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_2091cd7b7c77c6718795fcf336fb8285 @x0 @x1 @x2))
    :qid typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
  :named typing_Tm_abs_2091cd7b7c77c6718795fcf336fb8285))
; typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2226c2b9d8afa24bce571d7925345c66 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2226c2b9d8afa24bce571d7925345c66))
; typing_Tm_abs_2351f3e974c9368997c2f743f0392e92
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2351f3e974c9368997c2f743f0392e92 @x0))
    :qid typing_Tm_abs_2351f3e974c9368997c2f743f0392e92))
  :named typing_Tm_abs_2351f3e974c9368997c2f743f0392e92))
; typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_252b45a9bdba8de72410ffa8f147cf67 @x0))
    :qid typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
  :named typing_Tm_abs_252b45a9bdba8de72410ffa8f147cf67))
; typing_Tm_abs_25387e48948dfea511a0a1db4d011337
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_25387e48948dfea511a0a1db4d011337 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_25387e48948dfea511a0a1db4d011337))
; typing_Tm_abs_25c979e081dfd298722e301dba16738d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_25c979e081dfd298722e301dba16738d @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_25c979e081dfd298722e301dba16738d @x0 @x1))
    :qid typing_Tm_abs_25c979e081dfd298722e301dba16738d))
  :named typing_Tm_abs_25c979e081dfd298722e301dba16738d))
; typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8 @x0 @x1))
    :qid typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
  :named typing_Tm_abs_26d8b0a1690d41e1149c5856f6efb1e8))
; typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(298,33-299,41); use=FStar.FiniteSet.Base.fsti(298,33-299,41)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_28d632ee464d092f39c2ba3b603a633d @x0))
    :qid typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
  :named typing_Tm_abs_28d632ee464d092f39c2ba3b603a633d))
; typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(191,28-191,97); use=FStar.FiniteSet.Base.fsti(191,28-191,97)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_2a3837894fdc8929527d9eee51fb4d65 @x0))
    :qid typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
  :named typing_Tm_abs_2a3837894fdc8929527d9eee51fb4d65))
; typing_Tm_abs_2b732e474d0be9bfabae7af392d527b9
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2b732e474d0be9bfabae7af392d527b9 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2b732e474d0be9bfabae7af392d527b9))
; typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(412,28-413,50); use=FStar.FiniteSet.Base.fsti(412,28-413,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a @x0 @x1))
    :qid typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
  :named typing_Tm_abs_2c6d9cfd38f8108c3034bbcdd1a4ce2a))
; typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_2e06bb766cfbcf56ea12f7abc3f80628))
; typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c @x0 @x1))
    :qid typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
  :named typing_Tm_abs_2eb97243511e3f0ed36b29a92bfc2f6c))
; typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.length_zero_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(175,21-177,52); use=FStar.FiniteSet.Base.fsti(175,21-177,52)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2eba9615592f895aba899d2c0417a9cf @x0))
    :qid typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
  :named typing_Tm_abs_2eba9615592f895aba899d2c0417a9cf))
; typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(334,33-335,98); use=FStar.FiniteSet.Base.fsti(334,33-335,98)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4 @x0 @x1))
    :qid typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
  :named typing_Tm_abs_2f9cd4bc6a3f36535f4abe9cd78990f4))
; typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(375,33-376,86); use=FStar.FiniteSet.Base.fsti(375,33-376,86)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_3180c18d90a3dfac8aad194c836b60f5 @x0))
    :qid typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
  :named typing_Tm_abs_3180c18d90a3dfac8aad194c836b60f5))
; typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_35c28690bc18e850364e9a7409b15ae0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_35c28690bc18e850364e9a7409b15ae0))
; typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_39fdcc7fdd6df142aeb93c50ee123ead))
; typing_Tm_abs_3e350befd8a9204a46e0b07217193a66
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,45-252,49); use=FStar.FiniteSet.Base.fsti(251,45-252,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3e350befd8a9204a46e0b07217193a66 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_3e350befd8a9204a46e0b07217193a66 @x0 @x1 @x2))
    :qid typing_Tm_abs_3e350befd8a9204a46e0b07217193a66))
  :named typing_Tm_abs_3e350befd8a9204a46e0b07217193a66))
; typing_Tm_abs_44ceaa160d9591ed9fab79772911965c
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,33-261,36); use=FStar.FiniteSet.Base.fsti(260,33-261,36)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_44ceaa160d9591ed9fab79772911965c @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_44ceaa160d9591ed9fab79772911965c @x0))
    :qid typing_Tm_abs_44ceaa160d9591ed9fab79772911965c))
  :named typing_Tm_abs_44ceaa160d9591ed9fab79772911965c))
; typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(215,32-216,22); use=FStar.FiniteSet.Base.fsti(215,32-216,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4 @x0 @x1))
    :qid typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
  :named typing_Tm_abs_48bd8d2a75d46fd5f93bfcc2557322e4))
; typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_492f7f3e9210eaed43e5849e99b40522 @x0))
    :qid typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
  :named typing_Tm_abs_492f7f3e9210eaed43e5849e99b40522))
; typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_4b551b2766a7730315b1be7178d9e59b @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_4b551b2766a7730315b1be7178d9e59b @x0 @x1))
    :qid typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
  :named typing_Tm_abs_4b551b2766a7730315b1be7178d9e59b))
; typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_4b9cb388d2197913b463b889e06d4be8 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_4b9cb388d2197913b463b889e06d4be8))
; typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,33-353,47); use=FStar.FiniteSet.Base.fsti(352,33-353,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_4d93c5440f8fcd2ec38993132df44093 @x0))
    :qid typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
  :named typing_Tm_abs_4d93c5440f8fcd2ec38993132df44093))
; typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,33-270,36); use=FStar.FiniteSet.Base.fsti(269,33-270,36)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe @x0))
    :qid typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
  :named typing_Tm_abs_561100dd41e3b92f0a99a952b4b5b9fe))
; typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(316,33-317,62); use=FStar.FiniteSet.Base.fsti(316,33-317,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308 @x0 @x1))
    :qid typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
  :named typing_Tm_abs_5bbf39bf6e530ddc4b7dc8be289ff308))
; typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_5d1cefd81357a483d4f58c635b575d75 @x0))
    :qid typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
  :named typing_Tm_abs_5d1cefd81357a483d4f58c635b575d75))
; typing_Tm_abs_614899ea70c63f281968c3ef3775e082
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_614899ea70c63f281968c3ef3775e082 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_614899ea70c63f281968c3ef3775e082))
; typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9 @x0 @x1))
    :qid typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
  :named typing_Tm_abs_6175ee234126101ca6a2dc7c00a6a6e9))
; typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,33-344,60); use=FStar.FiniteSet.Base.fsti(343,33-344,60)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_63708d3e9c8c32873decf0d19ed60fa0 @x0))
    :qid typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
  :named typing_Tm_abs_63708d3e9c8c32873decf0d19ed60fa0))
; typing_Tm_abs_6a8a5bdc854457badf1a968c870b7442
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_6a8a5bdc854457badf1a968c870b7442 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_6a8a5bdc854457badf1a968c870b7442))
; typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,32-225,34); use=FStar.FiniteSet.Base.fsti(224,32-225,34)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6af39219f8d68f92df1c9e7bdfadadef @x0))
    :qid typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
  :named typing_Tm_abs_6af39219f8d68f92df1c9e7bdfadadef))
; typing_Tm_abs_6cb311574e99d6639e3074dc0669842a
;;; Fact-ids: Name FStar.FiniteSet.Base.subset_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(376,22-376,86); use=FStar.FiniteSet.Base.fsti(376,22-376,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_6cb311574e99d6639e3074dc0669842a @x0 @x1 @x2))
    :qid typing_Tm_abs_6cb311574e99d6639e3074dc0669842a))
  :named typing_Tm_abs_6cb311574e99d6639e3074dc0669842a))
; typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(280,33-281,93); use=FStar.FiniteSet.Base.fsti(280,33-281,93)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_6e21d3d883ff5cb65a4413ea26374f45 @x0))
    :qid typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
  :named typing_Tm_abs_6e21d3d883ff5cb65a4413ea26374f45))
; typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_70eb6ffd8ecde383b5510ac772258112 @x0 @x1))
    :qid typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
  :named typing_Tm_abs_70eb6ffd8ecde383b5510ac772258112))
; typing_Tm_abs_7496333d6afa32ad453db7953de61374
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(385,21-385,86); use=FStar.FiniteSet.Base.fsti(385,21-385,86)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_7496333d6afa32ad453db7953de61374 @x0 @x1 @x2))
    :qid typing_Tm_abs_7496333d6afa32ad453db7953de61374))
  :named typing_Tm_abs_7496333d6afa32ad453db7953de61374))
; typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_75e468fe3e835ccbd205b7b44045c8fd Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_75e468fe3e835ccbd205b7b44045c8fd))
; typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_7be25cd77e2f5cc119425762c06df74e @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_7be25cd77e2f5cc119425762c06df74e @x0 @x1))
    :qid typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
  :named typing_Tm_abs_7be25cd77e2f5cc119425762c06df74e))
; typing_Tm_abs_8c4f78e2e8773710c8a7500879581899
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_8c4f78e2e8773710c8a7500879581899 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_8c4f78e2e8773710c8a7500879581899 @x0 @x1 @x2))
    :qid typing_Tm_abs_8c4f78e2e8773710c8a7500879581899))
  :named typing_Tm_abs_8c4f78e2e8773710c8a7500879581899))
; typing_Tm_abs_925234d6412dafee6bac6b280228a3ed
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_925234d6412dafee6bac6b280228a3ed @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_925234d6412dafee6bac6b280228a3ed @x0))
    :qid typing_Tm_abs_925234d6412dafee6bac6b280228a3ed))
  :named typing_Tm_abs_925234d6412dafee6bac6b280228a3ed))
; typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_nonmember_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(242,32-243,66); use=FStar.FiniteSet.Base.fsti(242,32-243,66)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_956e72d74d1562cfe92f3dedd54f3369 @x0))
    :qid typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
  :named typing_Tm_abs_956e72d74d1562cfe92f3dedd54f3369))
; typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(198,21-198,94); use=FStar.FiniteSet.Base.fsti(198,21-198,94)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b @x0))
    :qid typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
  :named typing_Tm_abs_97fce0e3bf2e5ab33be7e44cefe05b2b))
; typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_981f9144dcd6c008c34607b9bc2180f1 @x0 @x1 @x2))
    :qid typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
  :named typing_Tm_abs_981f9144dcd6c008c34607b9bc2180f1))
; typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(325,33-326,62); use=FStar.FiniteSet.Base.fsti(325,33-326,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_9854602d628163e48fe0132ebebd2d4c @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_9854602d628163e48fe0132ebebd2d4c @x0 @x1))
    :qid typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
  :named typing_Tm_abs_9854602d628163e48fe0132ebebd2d4c))
; typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1
;;; Fact-ids: Name FStar.FiniteSet.Base.union_of_disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_98e2961b35625abb3a0e9132b1ce5db1 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_98e2961b35625abb3a0e9132b1ce5db1))
; typing_Tm_abs_995c6ef40612f845137b6adef9a5d429
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(251,33-252,49); use=FStar.FiniteSet.Base.fsti(251,33-252,49)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_995c6ef40612f845137b6adef9a5d429 @x0))
    :qid typing_Tm_abs_995c6ef40612f845137b6adef9a5d429))
  :named typing_Tm_abs_995c6ef40612f845137b6adef9a5d429))
; typing_Tm_abs_9a9925111eded2d594b8061e052188a0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_9a9925111eded2d594b8061e052188a0 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_9a9925111eded2d594b8061e052188a0))
; typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_9e103e1a1c7618d97cea7622fc181e64 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_9e103e1a1c7618d97cea7622fc181e64))
; typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a2b2b31b5f175aa2e130a0ea6ff96fff))
; typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,32-207,45); use=FStar.FiniteSet.Base.fsti(206,32-207,45)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d @x0))
    :qid typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
  :named typing_Tm_abs_a6b2764bebb6ddadd42d5e09604c4c7d))
; typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_second_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(269,45-270,36); use=FStar.FiniteSet.Base.fsti(269,45-270,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da @x0 @x1 @x2))
    :qid typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
  :named typing_Tm_abs_a81676e2d1f20e78ddcc0b7dc550c6da))
; typing_Tm_abs_a81688f3fa539788bea288c8cfb70a6c
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a81688f3fa539788bea288c8cfb70a6c Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a81688f3fa539788bea288c8cfb70a6c))
; typing_Tm_abs_a8ceb1e4480f23925305c6501a006416
;;; Fact-ids: Name FStar.FiniteSet.Base.remove_insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_a8ceb1e4480f23925305c6501a006416 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_a8ceb1e4480f23925305c6501a006416))
; typing_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ab1fdb17d9350e5b75fe42a339ec0043))
; typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ab2a6a5fd0ed992e7c8d4cf4f398009a))
; typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,33-290,56); use=FStar.FiniteSet.Base.fsti(289,33-290,56)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d @x0))
    :qid typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
  :named typing_Tm_abs_ab719a1b2fcdecac05ed28b23c4aa09d))
; typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(384,33-385,86); use=FStar.FiniteSet.Base.fsti(384,33-385,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ac13d37da711d6da5ba7669a11ea83dd @x0 @x1))
    :qid typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
  :named typing_Tm_abs_ac13d37da711d6da5ba7669a11ea83dd))
; typing_Tm_abs_b0c50d6719d1f2428a13f588d8825914
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_b0c50d6719d1f2428a13f588d8825914 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_b0c50d6719d1f2428a13f588d8825914))
; typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_b2acadf15e36de7a6e3ca1b473b193da Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_b2acadf15e36de7a6e3ca1b473b193da))
; typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(365,33-367,89); use=FStar.FiniteSet.Base.fsti(365,33-367,89)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_b3c9e14ff62725efe199e615b44267f0 @x0 @x1))
    :qid typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
  :named typing_Tm_abs_b3c9e14ff62725efe199e615b44267f0))
; typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_b45ffaf1b801778ac8f53ce7949034e8 @x0))
    :qid typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
  :named typing_Tm_abs_b45ffaf1b801778ac8f53ce7949034e8))
; typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(307,33-308,41); use=FStar.FiniteSet.Base.fsti(307,33-308,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bc90518925c9dc636386b241e3b3ad55 @x0 @x1))
    :qid typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
  :named typing_Tm_abs_bc90518925c9dc636386b241e3b3ad55))
; typing_Tm_abs_bca7de96708039b8a36669da00e715a3
;;; Fact-ids: Name FStar.FiniteSet.Base.equal_extensionality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(393,33-394,28); use=FStar.FiniteSet.Base.fsti(393,33-394,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bca7de96708039b8a36669da00e715a3 @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bca7de96708039b8a36669da00e715a3 @x0 @x1))
    :qid typing_Tm_abs_bca7de96708039b8a36669da00e715a3))
  :named typing_Tm_abs_bca7de96708039b8a36669da00e715a3))
; typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(343,45-344,60); use=FStar.FiniteSet.Base.fsti(343,45-344,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_bfa363e59321f21d41fe1018f997d2fa @x0 @x1))
    :qid typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
  :named typing_Tm_abs_bfa363e59321f21d41fe1018f997d2fa))
; typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_left_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_c1e49b27ff3fac15895ae558ebb724f6 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_c1e49b27ff3fac15895ae558ebb724f6))
; typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(289,45-290,56); use=FStar.FiniteSet.Base.fsti(289,45-290,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x0 @x1)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa @x0 @x1))
    :qid typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
  :named typing_Tm_abs_c26d9068dc17d1e3dd3fe53f7a6ea3fa))
; typing_Tm_abs_c73611edb3be9bd898a0acfddae4ef35
;;; Fact-ids: Name FStar.FiniteSet.Base.intersection_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_c73611edb3be9bd898a0acfddae4ef35 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_c73611edb3be9bd898a0acfddae4ef35))
; typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(224,39-225,34); use=FStar.FiniteSet.Base.fsti(224,39-225,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_c9780d93eeaff81cc902531fa39f68eb @x0 @x1))
    :qid typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
  :named typing_Tm_abs_c9780d93eeaff81cc902531fa39f68eb))
; typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e
;;; Fact-ids: Name FStar.FiniteSet.Base.union_contains_element_from_first_argument_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(260,45-261,36); use=FStar.FiniteSet.Base.fsti(260,45-261,36)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e @x0 @x1 @x2))
    :qid typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
  :named typing_Tm_abs_cb3a27266d2b1d5b3e76d13b88e9ba5e))
; typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20 @x0 @x1))
    :qid typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
  :named typing_Tm_abs_cc28b4fc5258e9381d09dc364f1a5e20))
; typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e
;;; Fact-ids: Name FStar.FiniteSet.Base.set_as_list_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(416,21-417,46); use=FStar.FiniteSet.Base.fsti(416,21-417,46)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_d323499f3ec7f3919402fd3516eca35e @x0))
    :qid typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
  :named typing_Tm_abs_d323499f3ec7f3919402fd3516eca35e))
; typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_remove_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(408,28-409,49); use=FStar.FiniteSet.Base.fsti(408,28-409,49)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_d64f006d1533aff2229ec0bf8d62da4b @x0))
    :qid typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
  :named typing_Tm_abs_d64f006d1533aff2229ec0bf8d62da4b))
; typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9
;;; Fact-ids: Name FStar.FiniteSet.Base.union_idempotent_right_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_da54b4fa500604acfe80b2a4cf0c38f9))
; typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_member_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(233,32-234,56); use=FStar.FiniteSet.Base.fsti(233,32-234,56)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_de1f265863e6aef7d88920e02c8dc9cf @x0))
    :qid typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
  :named typing_Tm_abs_de1f265863e6aef7d88920e02c8dc9cf))
; typing_Tm_abs_ded3021ca860463767f9f68f262fc957
;;; Fact-ids: Name FStar.FiniteSet.Base.singleton_cardinality_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_ded3021ca860463767f9f68f262fc957 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_ded3021ca860463767f9f68f262fc957))
; typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511
;;; Fact-ids: Name FStar.FiniteSet.Base.empty_set_contains_no_elements_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(166,21-166,81); use=FStar.FiniteSet.Base.fsti(166,21-166,81)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_dfe8b8c48241b7263d783a66f2a86511 @x0))
    :qid typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
  :named typing_Tm_abs_dfe8b8c48241b7263d783a66f2a86511))
; typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(403,24-403,99); use=FStar.FiniteSet.Base.fsti(403,24-403,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_e4d5c27bd38008d0e077071f95fe27e7 @x0 @x1 @x2))
    :qid typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
  :named typing_Tm_abs_e4d5c27bd38008d0e077071f95fe27e7))
; typing_Tm_abs_eb3abe62f6106a97cb693a786161b424
;;; Fact-ids: Name FStar.FiniteSet.Base.difference_doesnt_include_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(352,45-353,47); use=FStar.FiniteSet.Base.fsti(352,45-353,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_eb3abe62f6106a97cb693a786161b424 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_eb3abe62f6106a97cb693a786161b424 @x0 @x1 @x2))
    :qid typing_Tm_abs_eb3abe62f6106a97cb693a786161b424))
  :named typing_Tm_abs_eb3abe62f6106a97cb693a786161b424))
; typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d
;;; Fact-ids: Name FStar.FiniteSet.Base.disjoint_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(402,33-403,99); use=FStar.FiniteSet.Base.fsti(402,33-403,99)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0)
     (Tm_arrow_02e66b651ee6f98be8e6f33408e7630d @x0))
    :pattern ((Tm_abs_ec817f8cd782aa7907e72141ae619a8d @x0))
    :qid typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
  :named typing_Tm_abs_ec817f8cd782aa7907e72141ae619a8d))
; typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_fact; Namespace FStar.FiniteSet.Base
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(206,39-207,45); use=FStar.FiniteSet.Base.fsti(206,39-207,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_f2860f7cc02f9ba5be13a45e098182d1 @x0 @x1 @x2))
    :qid typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
  :named typing_Tm_abs_f2860f7cc02f9ba5be13a45e098182d1))
; typing_Tm_abs_f4379628b4e198c8b212959e7974b1e7
;;; Fact-ids: Name FStar.FiniteSet.Base.insert_contains_fact; Namespace FStar.FiniteSet.Base
(assert
 (! (HasType Tm_abs_f4379628b4e198c8b212959e7974b1e7 Tm_arrow_cbe71d0b63035c234f1c39f6e7cc005f)
  :named typing_Tm_abs_f4379628b4e198c8b212959e7974b1e7))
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
; tab : _: Prims.nat -> Pulse.Lib.RWLock.frac (_: Prims.nat -> Pulse.Lib.RWLock.frac)
(declare-fun x_22ef190aa4e07f32cf162be63c340289_0 () Term)
; _: nat -> frac
(declare-fun Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 () Term)
; kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 (Tm_type U_zero))
  :named kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
    :qid Pulse.Lib.RWLock_pre_typing_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
  :named Pulse.Lib.RWLock_pre_typing_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
     (and
      ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Pulse.Lib.RWLock.frac))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
    :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
  :named Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; binder_x_22ef190aa4e07f32cf162be63c340289_0
;;; Fact-ids: 
(assert
 (! (HasType x_22ef190aa4e07f32cf162be63c340289_0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
  :named binder_x_22ef190aa4e07f32cf162be63c340289_0))
; entries : Pulse.Lib.RWLock.index_set (Pulse.Lib.RWLock.index_set)
(declare-fun x_9826829295c023741252b493cd70092a_1 () Term)
; binder_x_9826829295c023741252b493cd70092a_1
;;; Fact-ids: 
(assert
 (! (HasType x_9826829295c023741252b493cd70092a_1 Pulse.Lib.RWLock.index_set)
  :named binder_x_9826829295c023741252b493cd70092a_1))

(declare-fun Tm_refine_837803667e62f4a603a08360cca9d560 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_837803667e62f4a603a08360cca9d560 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_837803667e62f4a603a08360cca9d560))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,40-95,32); use=Pulse.Lib.RWLock.fst(87,40-95,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_837803667e62f4a603a08360cca9d560)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.RWLock.index_set)
      ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      (Valid
       ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.FiniteSet.Base.cardinality Prims.nat @x1)
        (FStar.FiniteSet.Base.cardinality Prims.nat x_9826829295c023741252b493cd70092a_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_837803667e62f4a603a08360cca9d560))
    :qid refinement_interpretation_Tm_refine_837803667e62f4a603a08360cca9d560))
  :named refinement_interpretation_Tm_refine_837803667e62f4a603a08360cca9d560))
; haseq for Tm_refine_837803667e62f4a603a08360cca9d560
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_837803667e62f4a603a08360cca9d560))
   (Valid (Prims.hasEq U_zero Pulse.Lib.RWLock.index_set)))
  :named haseqTm_refine_837803667e62f4a603a08360cca9d560))
(declare-fun Pulse.Lib.RWLock.total_frac (Term Term) Term)


; tab: (_: nat -> frac) -> entries: index_set{Set.cardinality entries << Set.cardinality entries}   -> Tot frac
(declare-fun Tm_arrow_339a5226b09fabab519377bac9503b23 () Term)
; kinding_Tm_arrow_339a5226b09fabab519377bac9503b23
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_339a5226b09fabab519377bac9503b23 (Tm_type U_zero))
  :named kinding_Tm_arrow_339a5226b09fabab519377bac9503b23))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-95,32); use=Pulse.Lib.RWLock.fst(87,26-95,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_339a5226b09fabab519377bac9503b23)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_339a5226b09fabab519377bac9503b23))
    :qid Pulse.Lib.RWLock_pre_typing_Tm_arrow_339a5226b09fabab519377bac9503b23))
  :named Pulse.Lib.RWLock_pre_typing_Tm_arrow_339a5226b09fabab519377bac9503b23))
; interpretation_Tm_arrow_339a5226b09fabab519377bac9503b23
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-95,32); use=Pulse.Lib.RWLock.fst(87,26-95,32)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_339a5226b09fabab519377bac9503b23)
     (and
      ;; def=Pulse.Lib.RWLock.fst(87,26-95,32); use=Pulse.Lib.RWLock.fst(87,26-95,32)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
          (HasType @x2 Tm_refine_837803667e62f4a603a08360cca9d560))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Pulse.Lib.RWLock.frac))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_339a5226b09fabab519377bac9503b23.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.RWLock.fst(87,26-95,32); use=Pulse.Lib.RWLock.fst(87,26-95,32)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_339a5226b09fabab519377bac9503b23.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_339a5226b09fabab519377bac9503b23))
    :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_339a5226b09fabab519377bac9503b23))
  :named Pulse.Lib.RWLock_interpretation_Tm_arrow_339a5226b09fabab519377bac9503b23))
(declare-fun Pulse.Lib.RWLock.total_frac@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,8-87,18); use=Pulse.Lib.RWLock.fst(87,8-87,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Pulse.Lib.RWLock.total_frac@tok @x0) @x1)
     (Pulse.Lib.RWLock.total_frac @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Pulse.Lib.RWLock.total_frac@tok @x0) @x1))
    :qid token_correspondence_Pulse.Lib.RWLock.total_frac))
  :named token_correspondence_Pulse.Lib.RWLock.total_frac))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,8-87,18); use=Pulse.Lib.RWLock.fst(87,8-87,18)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.RWLock.total_frac@tok Tm_arrow_339a5226b09fabab519377bac9503b23))
     ;; def=Pulse.Lib.RWLock.fst(87,8-87,18); use=Pulse.Lib.RWLock.fst(87,8-87,18)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT Pulse.Lib.RWLock.total_frac@tok @x1) @x2)
        (Pulse.Lib.RWLock.total_frac @x1 @x2))
       :pattern ((Pulse.Lib.RWLock.total_frac @x1 @x2))
       :qid function_token_typing_Pulse.Lib.RWLock.total_frac.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.RWLock.total_frac@tok))
    :qid function_token_typing_Pulse.Lib.RWLock.total_frac))
  :named function_token_typing_Pulse.Lib.RWLock.total_frac))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,8-87,18); use=Pulse.Lib.RWLock.fst(87,8-87,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
      (HasType @x1 Tm_refine_837803667e62f4a603a08360cca9d560))
     (HasType (Pulse.Lib.RWLock.total_frac @x0 @x1) Pulse.Lib.RWLock.frac))
    :pattern ((Pulse.Lib.RWLock.total_frac @x0 @x1))
    :qid typing_Pulse.Lib.RWLock.total_frac))
  :named typing_Pulse.Lib.RWLock.total_frac))
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3a733cb41d0861d4ed49c48be591e48f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_3a733cb41d0861d4ed49c48be591e48f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_3a733cb41d0861d4ed49c48be591e48f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FiniteSet.Base.fsti(140,9-140,24); use=Pulse.Lib.RWLock.fst(89,2-95,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3a733cb41d0861d4ed49c48be591e48f)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.FiniteSet.Base.fsti(140,15-140,22); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      (BoxBool_proj_0 (FStar.FiniteSet.Base.mem Prims.nat @x1 x_9826829295c023741252b493cd70092a_1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3a733cb41d0861d4ed49c48be591e48f))
    :qid refinement_interpretation_Tm_refine_3a733cb41d0861d4ed49c48be591e48f))
  :named refinement_interpretation_Tm_refine_3a733cb41d0861d4ed49c48be591e48f))
; haseq for Tm_refine_3a733cb41d0861d4ed49c48be591e48f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_3a733cb41d0861d4ed49c48be591e48f))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_3a733cb41d0861d4ed49c48be591e48f))
; Encoding query formula : forall (pure_result: Prims.unit).
;   FStar.FiniteSet.Base.all_finite_set_facts ==>
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       (forall (any_result: Prims.nat).
;           FStar.FiniteSet.Base.cardinality entries == any_result ==>
;           (forall (return_val: Prims.nat).
;               return_val == FStar.FiniteSet.Base.cardinality entries ==>
;               FStar.FiniteSet.Base.cardinality entries == return_val ==>
;               (forall (any_result: Prims.bool).
;                   FStar.FiniteSet.Base.cardinality entries = 0 == any_result ==>
;                   (forall (k: Prims.pure_post Pulse.Lib.RWLock.frac).
;                       (forall (x: Pulse.Lib.RWLock.frac). {:pattern Prims.guard_free (k x)} k x) ==>
;                       ~(FStar.FiniteSet.Base.cardinality entries = 0 = true) ==>
;                       (forall (b: Prims.bool).
;                           FStar.FiniteSet.Base.cardinality entries = 0 == b ==>
;                           (forall (x: Prims.nat).
;                               (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;                               Prims.hasEq Prims.nat) /\
;                           Prims.hasEq Prims.nat /\
;                           (forall (any_result: Type0).
;                               Prims.nat == any_result ==>
;                               (exists (x: Prims.nat). FStar.FiniteSet.Base.mem x entries) /\
;                               (forall (any_result: Pulse.Lib.RWLock.index_set).
;                                   entries == any_result ==>
;                                   (forall (any_result:
;                                       x: Prims.nat{FStar.FiniteSet.Base.mem x entries}).
;                                       FStar.FiniteSet.Base.choose entries == any_result ==>
;                                       Prims.hasEq Prims.nat /\
;                                       Prims.hasEq Prims.nat /\
;                                       (forall (any_result: Type0).
;                                           Prims.nat == any_result ==>
;                                           (forall (any_result: FStar.FiniteSet.Base.set Prims.nat).
;                                               FStar.FiniteSet.Base.remove any_result entries ==
;                                               any_result ==>
;                                               FStar.FiniteSet.Base.cardinality any_result <<
;                                               FStar.FiniteSet.Base.cardinality entries /\
;                                               (forall (any_result:
;                                                   FStar.FiniteSet.Base.set Prims.nat).
;                                                   any_result == any_result ==>
;                                                   (forall (any_result: Pulse.Lib.RWLock.frac).
;                                                       Pulse.Lib.RWLock.total_frac tab any_result ==
;                                                       any_result ==>
;                                                       (forall (return_val: Pulse.Lib.RWLock.frac).
;                                                           return_val ==
;                                                           Pulse.Lib.RWLock.total_frac tab any_result ==>
;                                                           Pulse.Lib.RWLock.total_frac tab any_result ==
;                                                           return_val ==>
;                                                           (forall (any_result: FStar.Real.real).
;                                                               tab any_result +.
;                                                               Pulse.Lib.RWLock.total_frac tab
;                                                                 any_result ==
;                                                               any_result ==>
;                                                               tab any_result +.
;                                                               Pulse.Lib.RWLock.total_frac tab
;                                                                 any_result >=.
;                                                               0.0R)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec total_frac’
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
   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.RWLock.fst(89,6-89,32)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.unit)
       ;; def=FStar.FiniteSet.Base.fsti(456,47-456,69); use=Pulse.Lib.RWLock.fst(89,6-89,32)
       (Valid
        ;; def=FStar.FiniteSet.Base.fsti(456,47-456,69); use=Pulse.Lib.RWLock.fst(89,6-89,32)
        (FStar.FiniteSet.Base.all_finite_set_facts Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      (and
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type U_zero))
           ;; def=FStar.FiniteSet.Base.fsti(69,18-69,19); use=Pulse.Lib.RWLock.fst(89,2-95,32)
           (= Prims.nat @x1))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.nat)
              ;; def=FStar.FiniteSet.Base.fsti(70,9-70,12); use=Pulse.Lib.RWLock.fst(90,5-90,28)
              (=
               (FStar.FiniteSet.Base.cardinality Prims.nat x_9826829295c023741252b493cd70092a_1)
               @x2))
             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.RWLock.fst(89,2-95,32)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                 (=
                  @x3
                  (FStar.FiniteSet.Base.cardinality Prims.nat x_9826829295c023741252b493cd70092a_1))
                 ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                 (=
                  (FStar.FiniteSet.Base.cardinality Prims.nat x_9826829295c023741252b493cd70092a_1)
                  @x3))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.bool)
                    ;; def=Pulse.Lib.RWLock.fst(90,5-90,32); use=Pulse.Lib.RWLock.fst(90,5-90,32)
                    (=
                     (Prims.op_Equality
                      Prims.int
                      (FStar.FiniteSet.Base.cardinality
                       Prims.nat
                       x_9826829295c023741252b493cd70092a_1)
                      (BoxInt 0))
                     @x4))
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 (Prims.pure_post U_zero Pulse.Lib.RWLock.frac))
                       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                       (forall ((@x6 Term))
                        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                          (ApplyTT @x5 @x6))
                         :pattern ((ApplyTT @x5 @x6))
                         :qid @query.6))
                       ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                       (not
                        ;; def=Pulse.Lib.RWLock.fst(90,5-90,32); use=Pulse.Lib.RWLock.fst(90,5-90,32)
                        (=
                         (Prims.op_Equality
                          Prims.int
                          (FStar.FiniteSet.Base.cardinality
                           Prims.nat
                           x_9826829295c023741252b493cd70092a_1)
                          (BoxInt 0))
                         (BoxBool true))))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.bool)
                          ;; def=Pulse.Lib.RWLock.fst(90,5-95,32); use=Pulse.Lib.RWLock.fst(90,5-95,32)
                          (=
                           (Prims.op_Equality
                            Prims.int
                            (FStar.FiniteSet.Base.cardinality
                             Prims.nat
                             x_9826829295c023741252b493cd70092a_1)
                            (BoxInt 0))
                           @x6))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                         (and
                          ;; def=Pulse.Lib.RWLock.fst(92,6-95,32); use=Pulse.Lib.RWLock.fst(92,6-95,32)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 Prims.nat)
                             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(93,16-93,22)
                             (or
                              label_2
                              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(93,16-93,22)
                              (Valid
                               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(93,16-93,22)
                               (Prims.hasEq U_zero Prims.nat))))
                            :qid @query.8))
                          ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
                          (or
                           label_3
                           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                           (Valid
                            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                            (Prims.hasEq U_zero Prims.nat)))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType @x7 (Tm_type U_zero))
                              ;; def=FStar.FiniteSet.Base.fsti(139,13-139,14); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                              (= Prims.nat @x7))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                             (and
                              ;; def=FStar.FiniteSet.Base.fsti(139,34-139,51); use=Pulse.Lib.RWLock.fst(93,23-93,30)
                              (or
                               label_4
                               ;; def=FStar.FiniteSet.Base.fsti(139,34-139,51); use=Pulse.Lib.RWLock.fst(93,23-93,30)
                               (exists ((@x8 Term))
                                (! (and
                                  (HasType @x8 Prims.nat)
                                  ;; def=FStar.FiniteSet.Base.fsti(139,44-139,51); use=Pulse.Lib.RWLock.fst(93,23-93,30)
                                  (BoxBool_proj_0
                                   (FStar.FiniteSet.Base.mem
                                    Prims.nat
                                    @x8
                                    x_9826829295c023741252b493cd70092a_1)))
                                 :qid @query.10)))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 Pulse.Lib.RWLock.index_set)
                                  ;; def=FStar.FiniteSet.Base.fsti(139,25-139,26); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                  (= x_9826829295c023741252b493cd70092a_1 @x8))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Tm_refine_3a733cb41d0861d4ed49c48be591e48f)
                                     ;; def=Pulse.Lib.RWLock.fst(93,8-93,30); use=Pulse.Lib.RWLock.fst(93,8-93,30)
                                     (=
                                      (FStar.FiniteSet.Base.choose
                                       Prims.nat
                                       x_9826829295c023741252b493cd70092a_1)
                                      @x9))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                    (and
                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
                                     (or
                                      label_5
                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(93,33-95,32)
                                      (Valid
                                       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(93,33-95,32)
                                       (Prims.hasEq U_zero Prims.nat)))
                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
                                     (or
                                      label_6
                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                      (Valid
                                       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                       (Prims.hasEq U_zero Prims.nat)))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (and
                                         (HasType @x10 (Tm_type U_zero))
                                         ;; def=FStar.FiniteSet.Base.fsti(144,13-144,14); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                         (= Prims.nat @x10))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 (FStar.FiniteSet.Base.set Prims.nat))
                                            ;; def=Pulse.Lib.RWLock.fst(94,8-94,35); use=Pulse.Lib.RWLock.fst(94,8-94,35)
                                            (=
                                             (FStar.FiniteSet.Base.remove
                                              Prims.nat
                                              @x9
                                              x_9826829295c023741252b493cd70092a_1)
                                             @x11))
                                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                           (and
                                            ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(95,28-95,32)
                                            (or
                                             label_7
                                             ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(95,28-95,32)
                                             (Valid
                                              ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(95,28-95,32)
                                              (Prims.precedes
                                               U_zero
                                               U_zero
                                               Prims.nat
                                               Prims.nat
                                               (FStar.FiniteSet.Base.cardinality Prims.nat @x11)
                                               (FStar.FiniteSet.Base.cardinality
                                                Prims.nat
                                                x_9826829295c023741252b493cd70092a_1))))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (and
                                                (HasType @x12 (FStar.FiniteSet.Base.set Prims.nat))
                                                ;; def=Pulse.Lib.RWLock.fst(87,40-94,12); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                (= @x11 @x12))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x13 Pulse.Lib.RWLock.frac)
                                                   ;; def=Pulse.Lib.RWLock.fst(88,6-95,32); use=Pulse.Lib.RWLock.fst(95,13-95,32)
                                                   (=
                                                    (Pulse.Lib.RWLock.total_frac
                                                     x_22ef190aa4e07f32cf162be63c340289_0
                                                     @x11)
                                                    @x13))
                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x14 Pulse.Lib.RWLock.frac)
                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                      (=
                                                       @x14
                                                       (Pulse.Lib.RWLock.total_frac
                                                        x_22ef190aa4e07f32cf162be63c340289_0
                                                        @x11))
                                                      ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                      (=
                                                       (Pulse.Lib.RWLock.total_frac
                                                        x_22ef190aa4e07f32cf162be63c340289_0
                                                        @x11)
                                                       @x14))
                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x15 FStar.Real.real)
                                                         ;; def=Pulse.Lib.RWLock.fst(88,6-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
                                                         (=
                                                          (FStar.Real.op_Plus_Dot
                                                           (ApplyTT
                                                            x_22ef190aa4e07f32cf162be63c340289_0
                                                            @x9)
                                                           (Pulse.Lib.RWLock.total_frac
                                                            x_22ef190aa4e07f32cf162be63c340289_0
                                                            @x11))
                                                          @x15))
                                                        ;; def=Pulse.Lib.RWLock.fst(82,20-82,30); use=Pulse.Lib.RWLock.fst(95,4-95,32)
                                                        (or
                                                         label_8
                                                         ;; def=Pulse.Lib.RWLock.fst(82,20-82,30); use=Pulse.Lib.RWLock.fst(95,4-95,32)
                                                         (Valid
                                                          ;; def=Pulse.Lib.RWLock.fst(82,20-82,30); use=Pulse.Lib.RWLock.fst(95,4-95,32)
                                                          (FStar.Real.op_Greater_Equals_Dot
                                                           (FStar.Real.op_Plus_Dot
                                                            (ApplyTT
                                                             x_22ef190aa4e07f32cf162be63c340289_0
                                                             @x9)
                                                            (Pulse.Lib.RWLock.total_frac
                                                             x_22ef190aa4e07f32cf162be63c340289_0
                                                             @x11))
                                                           (BoxReal 0.0)))))
                                                       :qid @query.18)))
                                                    :qid @query.17)))
                                                 :qid @query.16)))
                                              :qid @query.15))))
                                          :qid @query.14)))
                                       :qid @query.13))))
                                   :qid @query.12)))
                                :qid @query.11))))
                            :qid @query.9))))
                        :qid @query.7)))
                     :qid @query.5)))
                  :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.RWLock.total_frac, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: nat -> frac
(declare-fun Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 () Term)
; kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 (Tm_type U_zero))
  :named kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
    :qid Pulse.Lib.RWLock_pre_typing_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
  :named Pulse.Lib.RWLock_pre_typing_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
     (and
      ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Pulse.Lib.RWLock.frac))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
    :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
  :named Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))


(declare-fun Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,40-95,32); use=Pulse.Lib.RWLock.fst(87,40-95,32)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
  :named refinement_kinding_Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,40-95,32); use=Pulse.Lib.RWLock.fst(87,40-95,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.RWLock.index_set)
      ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
      (Valid
       ;; def=Pulse.Lib.RWLock.fst(89,2-95,32); use=Pulse.Lib.RWLock.fst(89,2-95,32)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.FiniteSet.Base.cardinality Prims.nat @x1)
        (FStar.FiniteSet.Base.cardinality Prims.nat @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x2)))
    :qid refinement_interpretation_Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
  :named refinement_interpretation_Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
; haseq for Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,40-95,32); use=Pulse.Lib.RWLock.fst(87,40-95,32)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.RWLock.index_set)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x0))))
    :qid haseqTm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
  :named haseqTm_refine_d4e8d841a87cfcdfd6c3d22c003a5251))
; Encoding query formula : forall (tab: (_: Prims.nat -> Pulse.Lib.RWLock.frac)) (entries: Pulse.Lib.RWLock.index_set).
;   (forall (tab: (_: Prims.nat -> Pulse.Lib.RWLock.frac)).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (entries: Pulse.Lib.RWLock.index_set).
;         Prims.hasEq Prims.nat /\
;         (forall (any_result: Type0).
;             Prims.nat == any_result ==>
;             (forall (any_result: Prims.nat).
;                 FStar.FiniteSet.Base.cardinality entries == any_result ==> Prims.hasEq Prims.nat))) /\
;   (forall (tab: (_: Prims.nat -> Pulse.Lib.RWLock.frac))
;       (entries:
;       Pulse.Lib.RWLock.index_set
;         {FStar.FiniteSet.Base.cardinality entries << FStar.FiniteSet.Base.cardinality entries}).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq Prims.nat)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec total_frac’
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
   ;; def=Pulse.Lib.RWLock.fst(87,0-95,32); use=Pulse.Lib.RWLock.fst(87,0-95,32)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
       (HasType @x1 Pulse.Lib.RWLock.index_set))
      ;; def=Pulse.Lib.RWLock.fst(87,0-95,32); use=Pulse.Lib.RWLock.fst(87,0-95,32)
      (and
       ;; def=Pulse.Lib.RWLock.fst(87,0-95,32); use=Pulse.Lib.RWLock.fst(87,0-95,32)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
          ;; def=Pulse.Lib.RWLock.fst(87,26-95,32); use=Pulse.Lib.RWLock.fst(87,26-95,32)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Pulse.Lib.RWLock.index_set)
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(87,40-95,32)
             (and
              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
              (or
               label_1
               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,40-95,32)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                (Prims.hasEq U_zero Prims.nat)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(87,40-95,32)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Tm_type U_zero))
                  ;; def=FStar.FiniteSet.Base.fsti(69,18-69,19); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                  (= Prims.nat @x4))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.nat)
                     ;; def=Pulse.Lib.RWLock.fst(87,40-95,32); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                     (= (FStar.FiniteSet.Base.cardinality Prims.nat @x3) @x5))
                    ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
                    (or
                     label_2
                     ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                     (Valid
                      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,40-95,32)
                      (Prims.hasEq U_zero Prims.nat))))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Pulse.Lib.RWLock.fst(87,0-95,32); use=Pulse.Lib.RWLock.fst(87,0-95,32)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
           (HasType @x3 (Tm_refine_d4e8d841a87cfcdfd6c3d22c003a5251 @x1)))
          ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
          (or
           label_3
           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,26-95,32)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(87,26-95,32)
            (Prims.hasEq U_zero Prims.nat))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.RWLock.total_frac, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.RWLock.table_spec () Term)
; _: nat -> frac
(declare-fun Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 () Term)
; interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: Name Pulse.Lib.RWLock.total_frac; Namespace Pulse.Lib.RWLock
(assert
 (! ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
     (and
      ;; def=Pulse.Lib.RWLock.fst(87,26-87,37); use=Pulse.Lib.RWLock.fst(87,26-87,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Pulse.Lib.RWLock.frac))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
    :qid Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
  :named Pulse.Lib.RWLock_interpretation_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; Equation for Pulse.Lib.RWLock.table_spec
;;; Fact-ids: Name Pulse.Lib.RWLock.table_spec; Namespace Pulse.Lib.RWLock
(assert
 (! (= Pulse.Lib.RWLock.table_spec Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350)
  :named equation_Pulse.Lib.RWLock.table_spec))
; function token typing
;;; Fact-ids: Name Pulse.Lib.RWLock.table_spec; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.table_spec (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.RWLock.table_spec))
; kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350
;;; Fact-ids: Name Pulse.Lib.RWLock.total_frac; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350 (Tm_type U_zero))
  :named kinding_Tm_arrow_5ad192b13be21c5c9376a8eb0de9e350))
; free var typing
;;; Fact-ids: Name Pulse.Lib.RWLock.table_spec; Namespace Pulse.Lib.RWLock
(assert
 (! (HasType Pulse.Lib.RWLock.table_spec (Tm_type U_zero)) :named typing_Pulse.Lib.RWLock.table_spec))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a3c4c5aad631068ee09890626f995cbb () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a3c4c5aad631068ee09890626f995cbb (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a3c4c5aad631068ee09890626f995cbb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-642,24); use=Pulse.Lib.RWLock.fst(101,10-101,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a3c4c5aad631068ee09890626f995cbb)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,10-101,11)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,10-101,11)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a3c4c5aad631068ee09890626f995cbb))
    :qid refinement_interpretation_Tm_refine_a3c4c5aad631068ee09890626f995cbb))
  :named refinement_interpretation_Tm_refine_a3c4c5aad631068ee09890626f995cbb))
; haseq for Tm_refine_a3c4c5aad631068ee09890626f995cbb
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a3c4c5aad631068ee09890626f995cbb))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_a3c4c5aad631068ee09890626f995cbb))


; Encoding query formula : forall (tab: Pulse.Lib.RWLock.table_spec) (size: Prims.nat) (entries: Pulse.Lib.RWLock.index_set).
;   (* - Could not prove post-condition *)
;   (forall (i: Prims.int{i >= 0 /\ i >= 0}).
;       (~(i >= size) ==>
;         Prims.hasEq Prims.nat /\
;         (forall (any_result: Type0). Prims.nat == any_result ==> i >= 0 /\ i >= 0 ==> i >= 0)) /\
;       (i >= size \/ Prims.op_Negation (FStar.FiniteSet.Base.mem i entries) ==>
;         i >= 0 /\ i >= 0 ==> i >= 0)) /\
;   ((forall (i: Prims.int{i >= 0 /\ i >= 0}).
;         i >= size \/ Prims.op_Negation (FStar.FiniteSet.Base.mem i entries) ==> tab i == 0.0R) ==>
;     (forall (i: Prims.int{i >= 0}).
;         (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;         Prims.hasEq Prims.nat))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let table_spec_well_formed’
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
       (HasType @x0 Pulse.Lib.RWLock.table_spec)
       (HasType @x1 Prims.nat)
       (HasType @x2 Pulse.Lib.RWLock.index_set))
      ;; def=Pulse.Lib.RWLock.fst(101,2-102,46); use=Pulse.Lib.RWLock.fst(101,2-102,46)
      (and
       ;; def=Pulse.Lib.RWLock.fst(101,2-102,46); use=Pulse.Lib.RWLock.fst(101,2-102,46)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_a3c4c5aad631068ee09890626f995cbb)
          ;; def=Pulse.Lib.RWLock.fst(101,10-101,51); use=Pulse.Lib.RWLock.fst(101,13-101,61)
          (and
           (implies
            ;; def=Pulse.Lib.RWLock.fst(101,13-101,22); use=Pulse.Lib.RWLock.fst(101,13-101,22)
            (not
             ;; def=Pulse.Lib.RWLock.fst(101,13-101,22); use=Pulse.Lib.RWLock.fst(101,13-101,22)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1)))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.RWLock.fst(101,13-101,51)
            (and
             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
             (or
              label_1
              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(101,13-101,51)
              (Valid
               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(101,13-101,51)
               (Prims.hasEq U_zero Prims.nat)))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.RWLock.fst(101,13-101,51)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (Tm_type U_zero))
                 ;; def=FStar.FiniteSet.Base.fsti(52,10-52,11); use=Pulse.Lib.RWLock.fst(101,13-101,51)
                 (= Prims.nat @x4)
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,31-101,32)
                 (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,31-101,32)
                 (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,31-101,32)
                (or
                 label_2
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,31-101,32)
                 (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
               :qid @query.2))))
           (implies
            (and
             ;; def=Pulse.Lib.RWLock.fst(101,13-101,51); use=Pulse.Lib.RWLock.fst(101,13-101,51)
             (or
              ;; def=Pulse.Lib.RWLock.fst(101,13-101,22); use=Pulse.Lib.RWLock.fst(101,13-101,22)
              (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
              (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem Prims.nat @x3 @x2))))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,60-101,61)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,60-101,61)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,60-101,61)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.RWLock.fst(101,60-101,61)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))))
         :qid @query.1))
       (implies
        ;; def=Pulse.Lib.RWLock.fst(101,2-101,70); use=Pulse.Lib.RWLock.fst(101,2-101,70)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Tm_refine_a3c4c5aad631068ee09890626f995cbb)
            ;; def=Pulse.Lib.RWLock.fst(101,13-101,51); use=Pulse.Lib.RWLock.fst(101,13-101,51)
            (or
             ;; def=Pulse.Lib.RWLock.fst(101,13-101,22); use=Pulse.Lib.RWLock.fst(101,13-101,22)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
             (not (BoxBool_proj_0 (FStar.FiniteSet.Base.mem Prims.nat @x3 @x2)))))
           ;; def=Pulse.Lib.RWLock.fst(101,56-101,69); use=Pulse.Lib.RWLock.fst(101,56-101,69)
           (= (ApplyTT @x0 @x3) (BoxReal 0.0)))
          :qid @query.3))
        ;; def=Pulse.Lib.RWLock.fst(101,2-102,46); use=Pulse.Lib.RWLock.fst(101,2-102,46)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 Tm_refine_542f9d4f129664613f2483a6c88bc7c2)
           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
           (or
            label_4
            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(102,13-102,45)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(102,13-102,45)
             (Prims.hasEq U_zero Prims.nat))))
          :qid @query.4)))))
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

; QUERY ID: (Pulse.Lib.RWLock.table_spec_well_formed, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (i: Prims.nat) (entries: Pulse.Lib.RWLock.index_set).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let remove_element’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Pulse.Lib.RWLock.index_set))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(85,24-85,27)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(106,2-106,22)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.RWLock.fst(106,2-106,22)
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

; QUERY ID: (Pulse.Lib.RWLock.remove_element, 1)
; STATUS: unsat
