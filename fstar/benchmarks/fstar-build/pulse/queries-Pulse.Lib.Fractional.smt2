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
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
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
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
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
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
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
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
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
; _: perm -> slprop
(declare-fun Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31 () Term)
; kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: 
(assert
 (! (HasType
   Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(33,17-33,31); use=Pulse.Lib.Fractional.fsti(33,17-33,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
    :qid Pulse.Lib.Fractional_pre_typing_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
  :named Pulse.Lib.Fractional_pre_typing_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
; interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(33,17-33,31); use=Pulse.Lib.Fractional.fsti(33,17-33,31)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
     (and
      ;; def=Pulse.Lib.Fractional.fsti(33,17-33,31); use=Pulse.Lib.Fractional.fsti(33,17-33,31)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
    :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
  :named Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (f1: PulseCore.FractionalPermission.perm)
;   (f2: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *) f1 +. f2 >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let share_t’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(34,31-34,41)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(34,31-34,41)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(34,31-34,41)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: perm -> slprop
(declare-fun Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31 () Term)
; interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(33,17-33,31); use=Pulse.Lib.Fractional.fsti(33,17-33,31)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
     (and
      ;; def=Pulse.Lib.Fractional.fsti(33,17-33,31); use=Pulse.Lib.Fractional.fsti(33,17-33,31)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
    :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
  :named Pulse.Lib.Fractional_interpretation_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
; kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! (HasType
   Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (f1: PulseCore.FractionalPermission.perm)
;   (f2: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.unit). (* - Could not prove post-condition *) f1 +. f2 >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gather_t’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm))
      ;; def=Pulse.Lib.Fractional.fsti(38,2-38,66); use=Pulse.Lib.Fractional.fsti(38,2-38,66)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.unit)
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(38,55-38,65)
         (or
          label_1
          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(38,55-38,65)
          (Valid
           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(38,55-38,65)
           (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x1 @x2) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.gather_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.Fractional.Mkfractional (Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Fractional.Mkfractional_@frac_gather (Term) Term)
; Projector
(declare-fun Pulse.Lib.Fractional.Mkfractional_@frac_share (Term) Term)
; Projector
(declare-fun Pulse.Lib.Fractional.Mkfractional_@p (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Fractional.fractional (Term) Term)
; token
(declare-fun Pulse.Lib.Fractional.fractional@tok () Term)
(declare-fun Pulse.Lib.Fractional.gather_t (Term Term Term) Term)
(declare-fun Pulse.Lib.Fractional.share_t (Term Term Term) Term)
(declare-fun Tm_abs_3328b0bac13375b078456971374a458b (Term Term Term) Term)
(declare-fun Tm_abs_620ffdc49e6a00a7d95e0d134b72248f (Term Term Term) Term)
; f1: perm -> f2: perm -> _: unit -> gather_t p f1 f2
(declare-fun Tm_arrow_b195458d0256aadfa59bc0f121d4b12b (Term) Term)
; f1: perm -> f2: perm -> _: unit -> share_t p f1 f2
(declare-fun Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 (Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
; Discriminator definition
(define-fun is-Pulse.Lib.Fractional.Mkfractional ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 143)
  (=
   __@x0
   (Pulse.Lib.Fractional.Mkfractional
    (Pulse.Lib.Fractional.Mkfractional_@p __@x0)
    (Pulse.Lib.Fractional.Mkfractional_@frac_share __@x0)
    (Pulse.Lib.Fractional.Mkfractional_@frac_gather __@x0)))))
; interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
     (and
      ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(47,20-47,66); use=Pulse.Lib.Fractional.fsti(47,20-47,66)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x1))
     (and
      ;; def=Pulse.Lib.Fractional.fsti(47,20-47,66); use=Pulse.Lib.Fractional.fsti(47,20-47,66)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 PulseCore.FractionalPermission.perm)
          (HasType @x3 PulseCore.FractionalPermission.perm)
          (HasType @x4 Prims.unit))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.Fractional.gather_t @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Fractional.fsti(47,20-47,66); use=Pulse.Lib.Fractional.fsti(47,20-47,66)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 PulseCore.FractionalPermission.perm) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b.2))
      ;; def=Pulse.Lib.Fractional.fsti(47,20-47,66); use=Pulse.Lib.Fractional.fsti(47,20-47,66)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 PulseCore.FractionalPermission.perm)
          (HasType @x3 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x1)))
    :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b))
  :named Pulse.Lib.Fractional_interpretation_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b))
; interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(44,19-44,64); use=Pulse.Lib.Fractional.fsti(44,19-44,64)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x1))
     (and
      ;; def=Pulse.Lib.Fractional.fsti(44,19-44,64); use=Pulse.Lib.Fractional.fsti(44,19-44,64)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 PulseCore.FractionalPermission.perm)
          (HasType @x3 PulseCore.FractionalPermission.perm)
          (HasType @x4 Prims.unit))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.Fractional.share_t @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Fractional.fsti(44,19-44,64); use=Pulse.Lib.Fractional.fsti(44,19-44,64)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 PulseCore.FractionalPermission.perm) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34.2))
      ;; def=Pulse.Lib.Fractional.fsti(44,19-44,64); use=Pulse.Lib.Fractional.fsti(44,19-44,64)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 PulseCore.FractionalPermission.perm)
          (HasType @x3 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x1)))
    :qid Pulse.Lib.Fractional_interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34))
  :named Pulse.Lib.Fractional_interpretation_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 143 (Term_constr_id (Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.Fractional.Mkfractional))
  :named constructor_distinct_Pulse.Lib.Fractional.Mkfractional))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term))
   (! (= 130 (Term_constr_id (Pulse.Lib.Fractional.fractional @x0)))
    :pattern ((Pulse.Lib.Fractional.fractional @x0))
    :qid constructor_distinct_Pulse.Lib.Fractional.fractional))
  :named constructor_distinct_Pulse.Lib.Fractional.fractional))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
      (Pulse.Lib.Fractional.fractional @x4))
     (and
      (HasTypeFuel @u0 @x4 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      (HasTypeFuel @u0 @x2 (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x4))
      (HasTypeFuel @u0 @x3 (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
       (Pulse.Lib.Fractional.fractional @x4)))
    :qid data_elim_Pulse.Lib.Fractional.Mkfractional))
  :named data_elim_Pulse.Lib.Fractional.Mkfractional))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      (HasTypeFuel @u0 @x2 (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x1)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
      (Pulse.Lib.Fractional.fractional @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
       (Pulse.Lib.Fractional.fractional @x1)))
    :qid data_typing_intro_Pulse.Lib.Fractional.Mkfractional@tok))
  :named data_typing_intro_Pulse.Lib.Fractional.Mkfractional@tok))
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
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Fractional.gather_t
;;; Fact-ids: Name Pulse.Lib.Fractional.gather_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(37,4-37,12); use=Pulse.Lib.Fractional.fsti(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Fractional.gather_t @x0 @x1 @x2)
     (Pulse.Lib.Core.stt_ghost
      U_zero
      Prims.unit
      (Pulse.Lib.Core.emp_inames Dummy_value)
      (Pulse.Lib.Core.op_Star_Star (ApplyTT @x0 @x1) (ApplyTT @x0 @x2))
      (Tm_abs_620ffdc49e6a00a7d95e0d134b72248f @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Fractional.gather_t @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Fractional.gather_t))
  :named equation_Pulse.Lib.Fractional.gather_t))
; Equation for Pulse.Lib.Fractional.share_t
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(33,4-33,11); use=Pulse.Lib.Fractional.fsti(33,4-33,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Fractional.share_t @x0 @x1 @x2)
     (Pulse.Lib.Core.stt_ghost
      U_zero
      Prims.unit
      (Pulse.Lib.Core.emp_inames Dummy_value)
      (ApplyTT @x0 (FStar.Real.op_Plus_Dot @x1 @x2))
      (Tm_abs_3328b0bac13375b078456971374a458b @x0 @x1 @x2)))
    :pattern ((Pulse.Lib.Fractional.share_t @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Fractional.share_t))
  :named equation_Pulse.Lib.Fractional.share_t))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! (= 131 (Term_constr_id Pulse.Lib.Fractional.fractional@tok))
  :named fresh_token_Pulse.Lib.Fractional.fractional@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Fractional.fractional @x2))
     (and
      (is-Pulse.Lib.Fractional.Mkfractional @x1)
      (= @x2 (Pulse.Lib.Fractional.Mkfractional_@p @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.Fractional.fractional @x2)))
    :qid fuel_guarded_inversion_Pulse.Lib.Fractional.fractional))
  :named fuel_guarded_inversion_Pulse.Lib.Fractional.fractional))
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
; interpretation_Tm_abs_3328b0bac13375b078456971374a458b
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(34,53-34,65); use=Pulse.Lib.Fractional.fsti(34,53-34,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3328b0bac13375b078456971374a458b @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star (ApplyTT @x1 @x2) (ApplyTT @x1 @x3)))
    :pattern ((ApplyTT (Tm_abs_3328b0bac13375b078456971374a458b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3328b0bac13375b078456971374a458b))
  :named interpretation_Tm_abs_3328b0bac13375b078456971374a458b))
; interpretation_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f
;;; Fact-ids: Name Pulse.Lib.Fractional.gather_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(38,53-38,65); use=Pulse.Lib.Fractional.fsti(38,53-38,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_620ffdc49e6a00a7d95e0d134b72248f @x1 @x2 @x3) @x0)
     (ApplyTT @x1 (FStar.Real.op_Plus_Dot @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_620ffdc49e6a00a7d95e0d134b72248f @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f))
  :named interpretation_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f))
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! (and
   (IsTotFun Pulse.Lib.Fractional.fractional@tok)
   ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      (HasType
       (Pulse.Lib.Fractional.fractional @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
     :pattern ((Pulse.Lib.Fractional.fractional @x0))
     :qid kinding_Pulse.Lib.Fractional.fractional@tok)))
  :named kinding_Pulse.Lib.Fractional.fractional@tok))
; kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; kinding_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(47,20-47,66); use=Pulse.Lib.Fractional.fsti(47,20-47,66)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_b195458d0256aadfa59bc0f121d4b12b @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b))
  :named kinding_Tm_arrow_b195458d0256aadfa59bc0f121d4b12b))
; kinding_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(44,19-44,64); use=Pulse.Lib.Fractional.fsti(44,19-44,64)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34))
  :named kinding_Tm_arrow_fbbdae2095e8c9661edefcf772ce9e34))
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Fractional.Mkfractional_@frac_gather (Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
     @x2)
    :pattern ((Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Fractional.Mkfractional_@frac_gather))
  :named projection_inverse_Pulse.Lib.Fractional.Mkfractional_@frac_gather))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Fractional.Mkfractional_@frac_share (Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
     @x1)
    :pattern ((Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Fractional.Mkfractional_@frac_share))
  :named projection_inverse_Pulse.Lib.Fractional.Mkfractional_@frac_share))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Fractional.Mkfractional_@p (Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Lib.Fractional.Mkfractional @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.Fractional.Mkfractional_@p))
  :named projection_inverse_Pulse.Lib.Fractional.Mkfractional_@p))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
      (Pulse.Lib.Fractional.fractional @x4))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Fractional.Mkfractional @x1 @x2 @x3)
       (Pulse.Lib.Fractional.fractional @x4)))
    :qid subterm_ordering_Pulse.Lib.Fractional.Mkfractional))
  :named subterm_ordering_Pulse.Lib.Fractional.Mkfractional))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Fractional.fractional; Namespace Pulse.Lib.Fractional; Name Pulse.Lib.Fractional.Mkfractional; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(42,6-42,16); use=Pulse.Lib.Fractional.fsti(42,6-42,16)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Fractional.fractional@tok @x0) (Pulse.Lib.Fractional.fractional @x0))
    :pattern ((ApplyTT Pulse.Lib.Fractional.fractional@tok @x0))
    :pattern ((Pulse.Lib.Fractional.fractional @x0))
    :qid token_correspondence_Pulse.Lib.Fractional.fractional@tok))
  :named token_correspondence_Pulse.Lib.Fractional.fractional@tok))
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
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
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
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_ghost; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(456,4-456,13); use=Pulse.Lib.Core.fsti(456,4-456,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Pulse.Lib.Core.inames)
      (HasType @x3 Pulse.Lib.Core.slprop)
      (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType
      (Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Core.stt_ghost))
  :named typing_Pulse.Lib.Core.stt_ghost))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Fractional.gather_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(37,4-37,12); use=Pulse.Lib.Fractional.fsti(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      (HasType @x1 PulseCore.FractionalPermission.perm)
      (HasType @x2 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.Lib.Fractional.gather_t @x0 @x1 @x2)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Fractional.gather_t @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Fractional.gather_t))
  :named typing_Pulse.Lib.Fractional.gather_t))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(33,4-33,11); use=Pulse.Lib.Fractional.fsti(33,4-33,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      (HasType @x1 PulseCore.FractionalPermission.perm)
      (HasType @x2 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.Lib.Fractional.share_t @x0 @x1 @x2)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Fractional.share_t @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Fractional.share_t))
  :named typing_Pulse.Lib.Fractional.share_t))
; typing_Tm_abs_3328b0bac13375b078456971374a458b
;;; Fact-ids: Name Pulse.Lib.Fractional.share_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(34,53-34,65); use=Pulse.Lib.Fractional.fsti(34,53-34,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3328b0bac13375b078456971374a458b @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_3328b0bac13375b078456971374a458b @x0 @x1 @x2))
    :qid typing_Tm_abs_3328b0bac13375b078456971374a458b))
  :named typing_Tm_abs_3328b0bac13375b078456971374a458b))
; typing_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f
;;; Fact-ids: Name Pulse.Lib.Fractional.gather_t; Namespace Pulse.Lib.Fractional
(assert
 (! ;; def=Pulse.Lib.Fractional.fsti(38,53-38,65); use=Pulse.Lib.Fractional.fsti(38,53-38,65)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_620ffdc49e6a00a7d95e0d134b72248f @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_620ffdc49e6a00a7d95e0d134b72248f @x0 @x1 @x2))
    :qid typing_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f))
  :named typing_Tm_abs_620ffdc49e6a00a7d95e0d134b72248f))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f2: PulseCore.FractionalPermission.perm)
;   (_: Prims.unit).
;   (* - Subtyping check failed\n  - Expected type PulseCore.FractionalPermission.perm got type FStar.Real.real *)
;   f1 +. f2 >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let do_share’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(52,33-52,43)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(52,71-52,92)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(52,71-52,92)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.do_share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f1: PulseCore.FractionalPermission.perm)
;   (f2: PulseCore.FractionalPermission.perm)
;   (_: Prims.unit)
;   (_: Prims.unit).
;   (* - Could not prove post-condition *) f1 +. f2 >. 0.0R
; Context: While encoding a query
; While typechecking the top-level declaration ‘let do_gather’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(56,57-56,67)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(56,71-56,93)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(56,71-56,93)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x2 @x3) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.do_gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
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
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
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
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (f: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). f /. 2.0R +. f /. 2.0R == f ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let half_plus_half’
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
      (HasType @x0 PulseCore.FractionalPermission.perm)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Fractional.fst(24,70-24,72)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(24,70-24,72)
              (or
               label_2
               ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(24,70-24,72)
               (=
                (FStar.Real.op_Plus_Dot
                 (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0))
                 (FStar.Real.op_Slash_Dot @x0 (BoxReal 2.0)))
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Fractional.fst(24,70-24,72)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Fractional.fst(24,70-24,72)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Fractional.fst(24,70-24,72)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Fractional.fst(24,70-24,72)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (Pulse.Lib.Fractional.half_plus_half, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fsti(62,10-63,23): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Fractional.fsti(59,0-63,23): post_hint_typing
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop)).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (_: Pulse.Lib.Fractional.fractional p).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (f: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;       (* - Could not prove post-condition *)
;       f /. 2.0R >. 0.0R /\
;       (forall (return_val: PulseCore.FractionalPermission.perm).
;           return_val == f /. 2.0R ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               p (f /. 2.0R) == any_result ==> f /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Fractional.share_half’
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
   ;; def=Pulse.Lib.Fractional.fsti(59,0-63,23); use=Pulse.Lib.Fractional.fsti(59,0-63,23)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      ;; def=Pulse.Lib.Fractional.fsti(60,20-63,23); use=Pulse.Lib.Fractional.fsti(60,20-63,23)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
         ;; def=Pulse.Lib.Fractional.fsti(60,39-63,23); use=Pulse.Lib.Fractional.fsti(60,39-63,23)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and (HasType @x2 PulseCore.FractionalPermission.perm) (HasType @x3 Prims.unit))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Fractional.fsti(62,10-63,23)
            (and
             ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(62,15-62,17)
             (or
              label_1
              ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(62,15-62,17)
              (Valid
               ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(62,15-62,17)
               (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0))))
             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Fractional.fsti(62,10-63,23)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 PulseCore.FractionalPermission.perm)
                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Fractional.fsti(62,10-63,23)
                 (= @x4 (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Fractional.fsti(62,10-63,23)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Fractional.fsti(62,10-63,23)
                    (= (ApplyTT @x0 (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))) @x5))
                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(63,15-63,17)
                   (or
                    label_2
                    ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(63,15-63,17)
                    (Valid
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(63,15-63,17)
                     (FStar.Real.op_Greater_Dot
                      (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
                      (BoxReal 0.0)))))
                  :qid @query.4)))
               :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_half, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fst(29,10-30,23): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Fractional.fst(32,2-34,43): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.share_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_half, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Fractional.half_plus_half (Term) Term)
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
      (=
       (FStar.Real.op_Plus_Dot
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2)))
    :qid refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; haseq for Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0))))
    :qid haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
(declare-fun Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
      (= @x2 (Pulse.Lib.Fractional.half_plus_half @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; haseq for Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1))))
    :qid haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: _: Prims.unit{f /. 2.0R +. f /. 2.0R == f})
;   (__: Prims.squash (__ == Pulse.Lib.Fractional.half_plus_half f)).
;   f /. 2.0R +. f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fst(33,19-33,47): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Fractional.fst(33,2-33,47): check_rewrite
; @Pulse.Lib.Fractional.fst(33,2-33,47): Tm_Rewrite
; @Pulse.Lib.Fractional.fst(33,2-33,47): check_bind
; @Pulse.Lib.Fractional.fst(33,2-33,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(33,2-33,47): check_assert
; @Pulse.Lib.Fractional.fst(33,2-33,47): Tm_ProofHintWithBinders
; @Pulse.Lib.Fractional.fst(32,2-34,43): check_bind
; @Pulse.Lib.Fractional.fst(32,2-34,43): Tm_Bind
; @Pulse.Lib.Fractional.fst(32,2-34,43): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.share_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
       (HasType @x4 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x3 @x2)))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot
         (FStar.Real.op_Plus_Dot
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_half, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
      (=
       (FStar.Real.op_Plus_Dot
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2)))
    :qid refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; haseq for Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0))))
    :qid haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
(declare-fun Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
      (= @x2 (Pulse.Lib.Fractional.half_plus_half @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; haseq for Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1))))
    :qid haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: _: Prims.unit{f /. 2.0R +. f /. 2.0R == f})
;   (__: Prims.squash (__ == Pulse.Lib.Fractional.half_plus_half f)).
;   p f == p (f /. 2.0R +. f /. 2.0R)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.share_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
       (HasType @x4 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x3 @x2)))
      ;; def=Pulse.Lib.Fractional.fst(33,10-33,47); use=Pulse.Lib.Fractional.fst(33,10-33,47)
      (or
       label_1
       ;; def=Pulse.Lib.Fractional.fst(33,10-33,47); use=Pulse.Lib.Fractional.fst(33,10-33,47)
       (=
        (ApplyTT @x0 @x2)
        (ApplyTT
         @x0
         (FStar.Real.op_Plus_Dot
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_half, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
      (=
       (FStar.Real.op_Plus_Dot
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2)))
    :qid refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; haseq for Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(32,2-32,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0))))
    :qid haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
(declare-fun Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
      (= @x2 (Pulse.Lib.Fractional.half_plus_half @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; haseq for Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-32,18); use=Pulse.Lib.Fractional.fst(32,2-32,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1))))
    :qid haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: _: Prims.unit{f /. 2.0R +. f /. 2.0R == f})
;   (__: Prims.squash (__ == Pulse.Lib.Fractional.half_plus_half f))
;   (__: Prims.unit).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fst(34,2-34,10): core_check_term_at_type
; @Pulse.Lib.Fractional.fst(34,2-34,43): st
; @Pulse.Lib.Fractional.fst(34,2-34,43): Tm_ST
; @Pulse.Lib.Fractional.fst(34,2-34,43): Tm_Return
; @Pulse.Lib.Fractional.fst(33,2-33,47): check_bind
; @Pulse.Lib.Fractional.fst(33,2-33,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(33,2-33,47): check_assert
; @Pulse.Lib.Fractional.fst(33,2-33,47): Tm_ProofHintWithBinders
; @Pulse.Lib.Fractional.fst(32,2-34,43): check_bind
; @Pulse.Lib.Fractional.fst(32,2-34,43): Tm_Bind
; @Pulse.Lib.Fractional.fst(32,2-34,43): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.share_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
       (HasType @x4 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x3 @x2))
       (HasType @x5 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.share_half, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (_: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fsti(68,11-69,24): check_term_with_expected_type_and_effect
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop)).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (_: Pulse.Lib.Fractional.fractional p).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (f: PulseCore.FractionalPermission.perm).
;       f /. 2.0R >. 0.0R /\
;       (forall (return_val: PulseCore.FractionalPermission.perm).
;           return_val == f /. 2.0R ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               p (f /. 2.0R) == any_result ==> f /. 2.0R >. 0.0R))
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.Fractional.gather_half’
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
   ;; def=Pulse.Lib.Fractional.fsti(66,0-70,13); use=Pulse.Lib.Fractional.fsti(66,0-70,13)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
      ;; def=Pulse.Lib.Fractional.fsti(67,21-70,13); use=Pulse.Lib.Fractional.fsti(67,21-70,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
         ;; def=Pulse.Lib.Fractional.fsti(67,40-70,13); use=Pulse.Lib.Fractional.fsti(67,40-70,13)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 PulseCore.FractionalPermission.perm)
            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Fractional.fsti(67,61-70,13)
            (and
             ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(68,16-68,18)
             (or
              label_1
              ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(68,16-68,18)
              (Valid
               ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(68,16-68,18)
               (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0))))
             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Fractional.fsti(67,61-70,13)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 PulseCore.FractionalPermission.perm)
                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Fractional.fsti(67,61-70,13)
                 (= @x3 (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Fractional.fsti(67,61-70,13)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.Fractional.fsti(67,61-70,13)
                    (= (ApplyTT @x0 (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))) @x4))
                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(69,16-69,18)
                   (or
                    label_2
                    ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(69,16-69,18)
                    (Valid
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.Fractional.fsti(69,16-69,18)
                     (FStar.Real.op_Greater_Dot
                      (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
                      (BoxReal 0.0)))))
                  :qid @query.4)))
               :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.Fractional.gather_half, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm).
;   f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fst(39,11-40,24): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.gather_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.gather_half, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
      (=
       (FStar.Real.op_Plus_Dot
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2)))
    :qid refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; haseq for Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0))))
    :qid haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
(declare-fun Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
      (= @x2 (Pulse.Lib.Fractional.half_plus_half @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; haseq for Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1))))
    :qid haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit)
;   (__: _: Prims.unit{f /. 2.0R +. f /. 2.0R == f})
;   (__: Prims.squash (__ == Pulse.Lib.Fractional.half_plus_half f)).
;   f /. 2.0R +. f /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.Fractional.fst(45,10-45,38): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Fractional.fst(45,2-45,47): check_rewrite
; @Pulse.Lib.Fractional.fst(45,2-45,47): Tm_Rewrite
; @Pulse.Lib.Fractional.fst(45,2-45,47): check_bind
; @Pulse.Lib.Fractional.fst(45,2-45,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(45,2-45,47): check_assert
; @Pulse.Lib.Fractional.fst(45,2-45,47): Tm_ProofHintWithBinders
; @Pulse.Lib.Fractional.fst(44,2-45,47): check_bind
; @Pulse.Lib.Fractional.fst(44,2-45,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(43,2-45,47): check_bind
; @Pulse.Lib.Fractional.fst(43,2-45,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(43,2-45,47): check_bind
; @Pulse.Lib.Fractional.fst(43,2-45,47): Tm_Bind
; @Pulse.Lib.Fractional.fst(43,2-45,47): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.gather_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
       (HasType @x5 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x4 @x2)))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot
         (FStar.Real.op_Plus_Dot
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
         (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.Fractional.gather_half, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_kinding_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,38-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
      (=
       (FStar.Real.op_Plus_Dot
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
        (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0)))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2)))
    :qid refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named refinement_interpretation_Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
; haseq for Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,32-24,67); use=Pulse.Lib.Fractional.fst(44,2-44,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x0))))
    :qid haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
  :named haseqTm_refine_a6660abe6dc7e639ac56bd0cd9db936e))
(declare-fun Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_kinding_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
      (= @x2 (Pulse.Lib.Fractional.half_plus_half @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named refinement_interpretation_Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; haseq for Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Fractional.fst(24,4-44,18); use=Pulse.Lib.Fractional.fst(44,2-44,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x0 @x1))))
    :qid haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
  :named haseqTm_refine_84cf19555ea2fdca97e93716c3d3ecf7))
; Encoding query formula : forall (p: (_: PulseCore.FractionalPermission.perm -> Pulse.Lib.Core.slprop))
;   (d: Pulse.Lib.Fractional.fractional p)
;   (f: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit)
;   (__: _: Prims.unit{f /. 2.0R +. f /. 2.0R == f})
;   (__: Prims.squash (__ == Pulse.Lib.Fractional.half_plus_half f)).
;   p (f /. 2.0R +. f /. 2.0R) == p f
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Fractional.gather_half] (...)’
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
       (HasType @x0 Tm_arrow_a305cf0d9508ecab6f4f4223f4271c31)
       (HasType @x1 (Pulse.Lib.Fractional.fractional @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Prims.unit)
       (HasType @x4 (Tm_refine_a6660abe6dc7e639ac56bd0cd9db936e @x2))
       (HasType @x5 (Tm_refine_84cf19555ea2fdca97e93716c3d3ecf7 @x4 @x2)))
      ;; def=Pulse.Lib.Fractional.fst(45,10-45,47); use=Pulse.Lib.Fractional.fst(45,10-45,47)
      (or
       label_1
       ;; def=Pulse.Lib.Fractional.fst(45,10-45,47); use=Pulse.Lib.Fractional.fst(45,10-45,47)
       (=
        (ApplyTT
         @x0
         (FStar.Real.op_Plus_Dot
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))
          (FStar.Real.op_Slash_Dot @x2 (BoxReal 2.0))))
        (ApplyTT @x0 @x2))))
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

; QUERY ID: (Pulse.Lib.Fractional.gather_half, 4)
; STATUS: unsat
