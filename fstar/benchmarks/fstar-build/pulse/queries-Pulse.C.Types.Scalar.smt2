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
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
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
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.full (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
(declare-fun Pulse.C.Types.Scalar.mk_scalar (Term Term) Term)
(declare-fun Pulse.C.Types.Scalar.scalar (Term) Term)
(declare-fun Pulse.C.Types.Scalar.scalar_t (Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf (Term Term Term) Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Pulse.C.Types.Scalar.mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(27,40-27,52); use=Pulse.C.Types.Scalar.fsti(27,40-27,52)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
  :named refinement_kinding_Tm_refine_6460895dfc5e2a7e04b33a1757c84bfd))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Pulse.C.Types.Base.unknown; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(57,14-57,15); use=Pulse.C.Types.Base.fsti(57,48-57,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
  :named refinement_kinding_Tm_refine_ffc00121b6541d95c2aa627eb583ffd5))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v: t)
;   (p: PulseCore.FractionalPermission.perm)
;   (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;   Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v) /\
;   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;       (p <=. 1.0R ==> Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v)
;         p ==
;       ghost_result ==>
;       (forall (any_result: Prims.prop).
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v)
;                 p) ==
;           any_result ==>
;           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;               Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;               Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Scalar.mk_scalar_fractionable’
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
   ;; def=Pulse.C.Types.Scalar.fsti(34,0-40,24); use=Pulse.C.Types.Scalar.fsti(34,0-40,24)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 @x0)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 (Pulse.C.Types.Scalar.scalar_t @x0))
       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(39,62-39,71)
       (Valid
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(39,62-39,71)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x3))
       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(39,62-39,71)
       (Valid
        ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(39,62-39,71)
        (Pulse.C.Types.Base.full
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x3))
       ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(35,7-40,24)
       (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x3))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Pulse.C.Types.Scalar.scalar_t @x0))
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
             (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(39,38-39,49)
             (Pulse.C.Types.Base.fractionable
              (Pulse.C.Types.Scalar.scalar_t @x0)
              (Pulse.C.Types.Scalar.scalar @x0)
              @x4)))
           ;; def=Pulse.C.Types.Base.fsti(36,46-36,47); use=Pulse.C.Types.Scalar.fsti(35,7-40,24)
           (=
            (Pulse.C.Types.Base.mk_fraction
             (Pulse.C.Types.Scalar.scalar_t @x0)
             (Pulse.C.Types.Scalar.scalar @x0)
             (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
             @x2)
            @x4))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(35,7-40,24)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.prop)
              ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Scalar.fsti(35,7-40,24)
              (=
               (Pulse.C.Types.Base.fractionable
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                (Pulse.C.Types.Base.mk_fraction
                 (Pulse.C.Types.Scalar.scalar_t @x0)
                 (Pulse.C.Types.Scalar.scalar @x0)
                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                 @x2))
               @x5))
             ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                  (Pulse.C.Types.Base.fractionable
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x6))
                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                  (Pulse.C.Types.Base.full
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x6))
                 ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                 (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x6))
                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                (or
                 label_2
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                 (Valid
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(40,11-40,23)
                  (Pulse.C.Types.Base.fractionable
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.mk_scalar_fractionable, 1)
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;   Pulse.C.Types.Scalar.mk_scalar v1 == ghost_result ==>
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v1) /\
;   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;       (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v1)
;         p1 ==
;       ghost_result ==>
;       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;           Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;           Pulse.C.Types.Scalar.mk_scalar v2 == ghost_result ==>
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v2) /\
;           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;               (p2 <=. 1.0R ==>
;                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v2)
;                 p2 ==
;               ghost_result ==>
;               (forall (any_result: Prims.prop).
;                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v1)
;                     p1 ==
;                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v2)
;                     p2 ==
;                   any_result ==>
;                   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                       Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                       Pulse.C.Types.Scalar.mk_scalar v1 == ghost_result ==>
;                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v1) /\
;                       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                           (p1 <=. 1.0R ==>
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               ghost_result) ==>
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v1)
;                             p1 ==
;                           ghost_result ==>
;                           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                 ghost_result /\
;                               Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                               Pulse.C.Types.Scalar.mk_scalar v2 == ghost_result ==>
;                               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                 (Pulse.C.Types.Scalar.mk_scalar v2))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Scalar.mk_scalar_inj’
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
   ;; def=Pulse.C.Types.Scalar.fsti(42,0-49,95); use=Pulse.C.Types.Scalar.fsti(42,0-49,95)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 (Pulse.C.Types.Scalar.scalar_t @x0))
       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(47,37-47,46)
       (Valid
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(47,37-47,46)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x5))
       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(47,37-47,46)
       (Valid
        ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(47,37-47,46)
        (Pulse.C.Types.Base.full
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         @x5))
       ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
       (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x5))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
             (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(47,13-47,24)
             (Pulse.C.Types.Base.fractionable
              (Pulse.C.Types.Scalar.scalar_t @x0)
              (Pulse.C.Types.Scalar.scalar @x0)
              @x6)))
           ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
           (=
            (Pulse.C.Types.Base.mk_fraction
             (Pulse.C.Types.Scalar.scalar_t @x0)
             (Pulse.C.Types.Scalar.scalar @x0)
             (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
             @x3)
            @x6))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(47,81-47,90)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Pulse.C.Types.Scalar.scalar_t @x0))
              ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(47,81-47,90)
              (Valid
               ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(47,81-47,90)
               (Pulse.C.Types.Base.fractionable
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                @x7))
              ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(47,81-47,90)
              (Valid
               ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(47,81-47,90)
               (Pulse.C.Types.Base.full
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                @x7))
              ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
              (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x2) @x7))
             ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
             (and
              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
              (or
               label_2
               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                (Pulse.C.Types.Base.fractionable
                 (Pulse.C.Types.Scalar.scalar_t @x0)
                 (Pulse.C.Types.Scalar.scalar @x0)
                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x2))))
              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                  ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                  (implies
                   ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                   (Valid
                    ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                    (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
                   ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                   (Valid
                    ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(47,57-47,68)
                    (Pulse.C.Types.Base.fractionable
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     @x8)))
                  ;; def=Prims.fst(160,48-160,49); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
                  (=
                   (Pulse.C.Types.Base.mk_fraction
                    (Pulse.C.Types.Scalar.scalar_t @x0)
                    (Pulse.C.Types.Scalar.scalar @x0)
                    (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
                    @x4)
                   @x8))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 Prims.prop)
                     ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Scalar.fsti(43,7-49,95)
                     (=
                      (Prims.eq2
                       U_zero
                       (Pulse.C.Types.Scalar.scalar_t @x0)
                       (Pulse.C.Types.Base.mk_fraction
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                        @x3)
                       (Pulse.C.Types.Base.mk_fraction
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
                        @x4))
                      @x9))
                    ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (Pulse.C.Types.Scalar.scalar_t @x0))
                        ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                        (Valid
                         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                         (Pulse.C.Types.Base.fractionable
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          @x10))
                        ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                        (Valid
                         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                         (Pulse.C.Types.Base.full
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          @x10))
                        ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                        (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x10))
                       ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                       (and
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                        (or
                         label_3
                         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                         (Valid
                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                          (Pulse.C.Types.Base.fractionable
                           (Pulse.C.Types.Scalar.scalar_t @x0)
                           (Pulse.C.Types.Scalar.scalar @x0)
                           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
                        ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (Pulse.C.Types.Scalar.scalar_t @x0))
                            ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                            (implies
                             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                             (Valid
                              ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                              (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
                             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                             (Valid
                              ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                              (Pulse.C.Types.Base.fractionable
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               @x11)))
                            ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                            (=
                             (Pulse.C.Types.Base.mk_fraction
                              (Pulse.C.Types.Scalar.scalar_t @x0)
                              (Pulse.C.Types.Scalar.scalar @x0)
                              (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                              @x3)
                             @x11))
                           ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 (Pulse.C.Types.Scalar.scalar_t @x0))
                               ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                               (Valid
                                ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 @x12))
                               ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                               (Valid
                                ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                                (Pulse.C.Types.Base.full
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 @x12))
                               ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                               (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x2) @x12))
                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                              (or
                               label_4
                               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(48,11-48,33)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Scalar.mk_scalar_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.null (Term Term) Term)
(declare-fun Pulse.C.Types.Base.null_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ptr (Term Term) Term)
(declare-fun Pulse.C.Types.Base.ptr_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ref (Term Term) Term)
(declare-fun Tm_refine_f507d7736cb5cac1eb16032a71f8287a (Term Term) Term)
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
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,49-116,81); use=Pulse.C.Types.Base.fsti(116,49-116,81)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
  :named refinement_kinding_Tm_refine_f507d7736cb5cac1eb16032a71f8287a))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t)).
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v1) /\
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v2)
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(59,5-59,66): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0))))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,15-59,81)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,15-59,26)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,15-59,26)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,15-59,26)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,70-59,81)
       (or
        label_2
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,70-59,81)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(59,70-59,81)
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t)).
;   (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v1) /\
;     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v1) ==>
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v1)) /\
;   (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v2) /\
;     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v2) ==>
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v2))
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(65,2-65,32): core_check_term_at_type
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): st
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): Tm_ST
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0))))
      ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,62)
      (and
       (implies
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,33-65,47)
        (and
         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,33-65,47)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,33-65,47)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))
         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,33-65,47)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,33-65,47)
          (Pulse.C.Types.Base.full
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
        ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (or
         label_1
         ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
       (implies
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,48-65,62)
        (and
         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,48-65,62)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,48-65,62)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))
         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,48-65,62)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,48-65,62)
          (Pulse.C.Types.Base.full
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2))))
        ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (or
         label_2
         ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t)).
;   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v1) /\
;   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v2)
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): st
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): Tm_ST
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0))))
      ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
      (and
       ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,46); use=Pulse.C.Types.Scalar.fsti(55,10-65,46)
       (or
        label_1
        ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,46); use=Pulse.C.Types.Scalar.fsti(55,10-65,46)
        (Valid
         ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,46); use=Pulse.C.Types.Scalar.fsti(55,10-65,46)
         (Pulse.C.Types.Base.full
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
       ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
       (or
        label_2
        ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
        (Valid
         ;; def=Pulse.C.Types.Scalar.fsti(27,41-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
         (Pulse.C.Types.Base.full
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          (Pulse.C.Types.Scalar.mk_scalar @x0 @x2))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__: Prims.unit).
;   (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v1) /\
;     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v1) ==>
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v1) \/
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v1)) /\
;   (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v2) /\
;     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) (Pulse.C.Types.Scalar.mk_scalar v2) ==>
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v2) \/
;     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;       (Pulse.C.Types.Scalar.mk_scalar v2))
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): st
; @Pulse.C.Types.Scalar.fsti(65,2-65,70): Tm_ST
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
      (and
       (implies
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (and
         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))
         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.full
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
        ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (or
         label_1
         ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))
         ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
       (implies
        ;; def=Pulse.C.Types.Scalar.fsti(30,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (and
         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))
         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.full
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2))))
        ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
        (or
         label_2
         ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))
         ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
         (Valid
          ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Scalar.fsti(65,2-65,32)
          (Pulse.C.Types.Base.fractionable
           (Pulse.C.Types.Scalar.scalar_t @x0)
           (Pulse.C.Types.Scalar.scalar @x0)
           (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 4)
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
(declare-fun Tm_refine_5deded902d802cbced917691ebf9fb45 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
      (= (Pulse.C.Types.Scalar.mk_scalar @x2 @x3) (Pulse.C.Types.Scalar.mk_scalar @x2 @x4))
      ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
       (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 1.0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
; haseq for Tm_refine_5deded902d802cbced917691ebf9fb45
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_5deded902d802cbced917691ebf9fb45))
  :named haseqTm_refine_5deded902d802cbced917691ebf9fb45))
; Encoding query formula : forall (t: Type0)
;   (v1: t)
;   (v2: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.C.Types.Scalar.mk_scalar v1 == Pulse.C.Types.Scalar.mk_scalar v2 /\
;       p1 +. p2 <=. 1.0R)).
;   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v1)
;     1.0R ==
;   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;     (Pulse.C.Types.Scalar.mk_scalar v2)
;     1.0R
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(66,10-66,39): check_return
; @Pulse.C.Types.Scalar.fsti(66,10-66,39): Tm_Return
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4)))
      ;; def=Pulse.C.Types.Scalar.fsti(47,12-47,98); use=Pulse.C.Types.Scalar.fsti(66,10-66,23)
      (or
       label_1
       ;; def=Pulse.C.Types.Scalar.fsti(47,12-47,98); use=Pulse.C.Types.Scalar.fsti(66,10-66,23)
       (=
        (Pulse.C.Types.Base.mk_fraction
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
         (BoxReal 1.0))
        (Pulse.C.Types.Base.mk_fraction
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
         (Pulse.C.Types.Scalar.mk_scalar @x0 @x2)
         (BoxReal 1.0)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun Pulse.C.Types.Scalar.mk_scalar_inj (Term Term Term Term Term) Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5deded902d802cbced917691ebf9fb45 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
      (= (Pulse.C.Types.Scalar.mk_scalar @x2 @x3) (Pulse.C.Types.Scalar.mk_scalar @x2 @x4))
      ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
       (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 1.0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
; haseq for Tm_refine_5deded902d802cbced917691ebf9fb45
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_5deded902d802cbced917691ebf9fb45))
  :named haseqTm_refine_5deded902d802cbced917691ebf9fb45))

(declare-fun Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named refinement_kinding_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
      (= @x2 (Pulse.C.Types.Scalar.mk_scalar_inj @x3 @x4 @x5 (BoxReal 1.0) (BoxReal 1.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named refinement_interpretation_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
; haseq for Tm_refine_9481a6f8848ad90c65cd9d267c64ad31
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named haseqTm_refine_9481a6f8848ad90c65cd9d267c64ad31))
; Encoding query formula : forall (t: Type0) (v1: t) (v2: t) (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t)) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.C.Types.Scalar.mk_scalar v1 == Pulse.C.Types.Scalar.mk_scalar v2 /\
;       p1 +. p2 <=. 1.0R)) (__: _: Prims.unit{v1 == v2})
;   (__: Prims.squash (__ == Pulse.C.Types.Scalar.mk_scalar_inj v1 v2 1.0R 1.0R)).
;   v1 == v2 /\ p1 +. p2 <=. 1.0R
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(67,2-67,4): check_return
; @Pulse.C.Types.Scalar.fsti(67,2-67,4): Tm_Return
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x9 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x8 @x0 @x1 @x2)))
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,37); use=Pulse.C.Types.Scalar.fsti(55,10-62,37)
      (and
       ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,14); use=Pulse.C.Types.Scalar.fsti(55,10-62,14)
       (or
        label_1
        ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,14); use=Pulse.C.Types.Scalar.fsti(55,10-62,14)
        (= @x1 @x2))
       ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
       (or
        label_2
        ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
        (Valid
         ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
         (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 1.0))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5deded902d802cbced917691ebf9fb45 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_kinding_Tm_refine_5deded902d802cbced917691ebf9fb45))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-65,61); use=Pulse.C.Types.Scalar.fsti(55,10-65,61)
      (= (Pulse.C.Types.Scalar.mk_scalar @x2 @x3) (Pulse.C.Types.Scalar.mk_scalar @x2 @x4))
      ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(65,2-65,68)
       (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 1.0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
  :named refinement_interpretation_Tm_refine_5deded902d802cbced917691ebf9fb45))
; haseq for Tm_refine_5deded902d802cbced917691ebf9fb45
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(350,33-350,37); use=Pulse.C.Types.Scalar.fsti(55,10-65,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_5deded902d802cbced917691ebf9fb45))
  :named haseqTm_refine_5deded902d802cbced917691ebf9fb45))

(declare-fun Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named refinement_kinding_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
      (= @x2 (Pulse.C.Types.Scalar.mk_scalar_inj @x3 @x4 @x5 (BoxReal 1.0) (BoxReal 1.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named refinement_interpretation_Tm_refine_9481a6f8848ad90c65cd9d267c64ad31))
; haseq for Tm_refine_9481a6f8848ad90c65cd9d267c64ad31
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(42,0-66,39); use=Pulse.C.Types.Scalar.fsti(55,10-66,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9481a6f8848ad90c65cd9d267c64ad31))
  :named haseqTm_refine_9481a6f8848ad90c65cd9d267c64ad31))
(declare-fun Tm_refine_92b2289333bc16e260a39f4e6061e84f (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,37); use=Pulse.C.Types.Scalar.fsti(55,10-62,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_92b2289333bc16e260a39f4e6061e84f))
  :named refinement_kinding_Tm_refine_92b2289333bc16e260a39f4e6061e84f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,37); use=Pulse.C.Types.Scalar.fsti(55,10-62,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,14); use=Pulse.C.Types.Scalar.fsti(55,10-62,14)
      (= @x2 @x3)
      ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
      (Valid
       ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
       (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 1.0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92b2289333bc16e260a39f4e6061e84f))
  :named refinement_interpretation_Tm_refine_92b2289333bc16e260a39f4e6061e84f))
; haseq for Tm_refine_92b2289333bc16e260a39f4e6061e84f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,37); use=Pulse.C.Types.Scalar.fsti(55,10-62,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92b2289333bc16e260a39f4e6061e84f))
  :named haseqTm_refine_92b2289333bc16e260a39f4e6061e84f))
; Encoding query formula : forall (t: Type0) (v1: t) (v2: t) (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t)) (__: Prims.unit)
;   (__:
;   Prims.squash (Pulse.C.Types.Scalar.mk_scalar v1 == Pulse.C.Types.Scalar.mk_scalar v2 /\
;       p1 +. p2 <=. 1.0R)) (__: _: Prims.unit{v1 == v2})
;   (__: Prims.squash (__ == Pulse.C.Types.Scalar.mk_scalar_inj v1 v2 1.0R 1.0R)) (__: Prims.unit)
;   (__: Prims.squash (v1 == v2 /\ p1 +. p2 <=. 1.0R)).
;   v1 == v2 /\ p1 +. p2 <=. 1.0R
; Context: While encoding a query
; @Pulse.C.Types.Scalar.fsti(67,2-67,4): check_return
; @Pulse.C.Types.Scalar.fsti(67,2-67,4): Tm_Return
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): check_tot_bind
; @Pulse.C.Types.Scalar.fsti(65,71-67,4): Tm_TotBind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): check_bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_Bind
; @Pulse.C.Types.Scalar.fsti(65,2-67,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Scalar.scalar_unique] (...)’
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
       (HasType @x1 @x0)
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType
        @x5
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_5deded902d802cbced917691ebf9fb45 @x0 @x1 @x2 @x3 @x4))
       (HasType @x8 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x9 (Tm_refine_9481a6f8848ad90c65cd9d267c64ad31 @x8 @x0 @x1 @x2))
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_92b2289333bc16e260a39f4e6061e84f @x1 @x2 @x3 @x4)))
      ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,37); use=Pulse.C.Types.Scalar.fsti(55,10-62,37)
      (and
       ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,14); use=Pulse.C.Types.Scalar.fsti(55,10-62,14)
       (or
        label_1
        ;; def=Pulse.C.Types.Scalar.fsti(55,10-62,14); use=Pulse.C.Types.Scalar.fsti(55,10-62,14)
        (= @x1 @x2))
       ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
       (or
        label_2
        ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
        (Valid
         ;; def=Pulse.C.Types.Scalar.fsti(62,19-62,37); use=Pulse.C.Types.Scalar.fsti(62,19-62,37)
         (FStar.Real.op_Less_Equals_Dot (FStar.Real.op_Plus_Dot @x3 @x4) (BoxReal 1.0))))))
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

; QUERY ID: (Pulse.C.Types.Scalar.scalar_unique, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.pts_to (Term Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (v: FStar.Ghost.erased t)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.Scalar.scalar t))
;   (any_result: t).
;   v == any_result ==>
;   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;       Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;       Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;         (Pulse.C.Types.Scalar.mk_scalar v) /\
;       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;           (p <=. 1.0R ==>
;             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v)
;             p ==
;           ghost_result ==>
;           (forall (any_result: FStar.Ghost.erased (Pulse.C.Types.Scalar.scalar_t t)).
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v)
;                 p ==
;               any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.C.Types.Base.pts_to r
;                     (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v)
;                         p) ==
;                   any_result ==>
;                   (forall (v': t).
;                       (* - Could not prove post-condition *)
;                       forall (any_result: t).
;                         v == any_result ==>
;                         (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               ghost_result /\
;                             Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                             Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Scalar.read0’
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
   ;; def=Pulse.C.Types.Scalar.fsti(72,0-77,4); use=Pulse.C.Types.Scalar.fsti(72,0-77,4)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Ghost.erased U_zero @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType
        @x3
        (Pulse.C.Types.Base.ref
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)))
       (HasType @x4 @x0)
       ;; def=Pulse.C.Types.Scalar.fsti(27,26-74,63); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
       (= (FStar.Ghost.reveal U_zero @x0 @x1) @x4))
      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(74,37-74,46)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Pulse.C.Types.Scalar.scalar_t @x0))
          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(74,37-74,46)
          (Valid
           ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(74,37-74,46)
           (Pulse.C.Types.Base.fractionable
            (Pulse.C.Types.Scalar.scalar_t @x0)
            (Pulse.C.Types.Scalar.scalar @x0)
            @x5))
          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(74,37-74,46)
          (Valid
           ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(74,37-74,46)
           (Pulse.C.Types.Base.full
            (Pulse.C.Types.Scalar.scalar_t @x0)
            (Pulse.C.Types.Scalar.scalar @x0)
            @x5))
          ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
          (= (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x1)) @x5))
         ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
         (and
          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
          (or
           label_1
           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
           (Valid
            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
            (Pulse.C.Types.Base.fractionable
             (Pulse.C.Types.Scalar.scalar_t @x0)
             (Pulse.C.Types.Scalar.scalar @x0)
             (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x1)))))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
              ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
              (implies
               ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
                (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
               ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(74,13-74,24)
                (Pulse.C.Types.Base.fractionable
                 (Pulse.C.Types.Scalar.scalar_t @x0)
                 (Pulse.C.Types.Scalar.scalar @x0)
                 @x6)))
              ;; def=Pulse.C.Types.Scalar.fsti(72,15-77,4); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
              (=
               (Pulse.C.Types.Base.mk_fraction
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x1))
                @x2)
               @x6))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.Ghost.erased U_zero (Pulse.C.Types.Scalar.scalar_t @x0)))
                 ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
                 (=
                  (FStar.Ghost.hide
                   U_zero
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Base.mk_fraction
                    (Pulse.C.Types.Scalar.scalar_t @x0)
                    (Pulse.C.Types.Scalar.scalar @x0)
                    (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x1))
                    @x2))
                  @x7))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(220,22-220,25); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
                    (=
                     (Pulse.C.Types.Base.pts_to
                      (Pulse.C.Types.Scalar.scalar_t @x0)
                      (Pulse.C.Types.Scalar.scalar @x0)
                      @x3
                      (FStar.Ghost.hide
                       U_zero
                       (Pulse.C.Types.Scalar.scalar_t @x0)
                       (Pulse.C.Types.Base.mk_fraction
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        (Pulse.C.Types.Scalar.mk_scalar @x0 (FStar.Ghost.reveal U_zero @x0 @x1))
                        @x2)))
                     @x8))
                   ;; def=Pulse.C.Types.Scalar.fsti(72,15-77,4); use=Pulse.C.Types.Scalar.fsti(72,15-77,4)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 @x0)
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(75,13-77,3)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 @x0)
                          ;; def=Pulse.C.Types.Scalar.fsti(27,26-75,73); use=Pulse.C.Types.Scalar.fsti(75,13-77,3)
                          (= (FStar.Ghost.reveal U_zero @x0 @x1) @x10))
                         ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(75,47-75,56)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (Pulse.C.Types.Scalar.scalar_t @x0))
                             ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(75,47-75,56)
                             (Valid
                              ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(75,47-75,56)
                              (Pulse.C.Types.Base.fractionable
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               @x11))
                             ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(75,47-75,56)
                             (Valid
                              ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(75,47-75,56)
                              (Pulse.C.Types.Base.full
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               @x11))
                             ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(75,13-77,3)
                             (=
                              (Pulse.C.Types.Scalar.mk_scalar
                               @x0
                               (FStar.Ghost.reveal U_zero @x0 @x1))
                              @x11))
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(75,23-75,34)
                            (or
                             label_2
                             ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(75,23-75,34)
                             (Valid
                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(75,23-75,34)
                              (Pulse.C.Types.Base.fractionable
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               (Pulse.C.Types.Scalar.mk_scalar
                                @x0
                                (FStar.Ghost.reveal U_zero @x0 @x1))))))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read0, 1)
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
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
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
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0) (v: t).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;         Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;         Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;         (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;             Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;             Pulse.C.Types.Scalar.mk_scalar v == ghost_result ==>
;             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;               (Pulse.C.Types.Scalar.mk_scalar v))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           Pulse.C.Types.Scalar.mk_scalar v ==
;           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v)
;             1.0R ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_fraction_full_scalar’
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
      (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Scalar.fsti(82,2-82,4); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Pulse.C.Types.Scalar.scalar_t @x0))
              ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
              (Valid
               ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
               (Pulse.C.Types.Base.fractionable
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                @x3))
              ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
              (Valid
               ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
               (Pulse.C.Types.Base.full
                (Pulse.C.Types.Scalar.scalar_t @x0)
                (Pulse.C.Types.Scalar.scalar @x0)
                @x3))
              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
              (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x3))
             ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (Pulse.C.Types.Scalar.scalar_t @x0))
                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                  (Pulse.C.Types.Base.fractionable
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x4))
                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                  (Pulse.C.Types.Base.full
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x4))
                 ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                 (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x4))
                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(80,2-80,60)
                (or
                 label_1
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                 (Valid
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                  (Pulse.C.Types.Base.fractionable
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=Pulse.C.Types.Scalar.fsti(80,2-80,60); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
               (or
                label_3
                ;; def=Pulse.C.Types.Scalar.fsti(80,2-80,60); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                (=
                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                 (Pulse.C.Types.Base.mk_fraction
                  (Pulse.C.Types.Scalar.scalar_t @x0)
                  (Pulse.C.Types.Scalar.scalar @x0)
                  (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                  (BoxReal 1.0)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(82,2-82,4)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x2 @x3)))
            :qid @query.6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Scalar.mk_fraction_full_scalar, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (c: Pulse.C.Types.Scalar.scalar_t t)
;   (p: PulseCore.FractionalPermission.perm)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) c)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) c
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Scalar.get_scalar_value_mk_fraction’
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
   ;; def=Pulse.C.Types.Scalar.fsti(89,0-96,58); use=Pulse.C.Types.Scalar.fsti(89,0-96,58)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Scalar.scalar_t @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType
        @x3
        (Prims.squash
         (Pulse.C.Types.Base.fractionable
          (Pulse.C.Types.Scalar.scalar_t @x0)
          (Pulse.C.Types.Scalar.scalar @x0)
          @x1))))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(95,30-95,41)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(95,30-95,41)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(95,30-95,41)
        (Pulse.C.Types.Base.fractionable
         (Pulse.C.Types.Scalar.scalar_t @x0)
         (Pulse.C.Types.Scalar.scalar @x0)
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

; QUERY ID: (Pulse.C.Types.Scalar.get_scalar_value_mk_fraction, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Pulse.C.Types.Scalar.get_scalar_value (Term Term) Term)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; Lemma: Pulse.C.Types.Scalar.get_scalar_value_mk_fraction
;;; Fact-ids: Name Pulse.C.Types.Scalar.get_scalar_value_mk_fraction; Namespace Pulse.C.Types.Scalar
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.Scalar.scalar_t @x0))
      (HasType @x2 PulseCore.FractionalPermission.perm)
      ;; def=Pulse.C.Types.Scalar.fsti(94,12-94,39); use=Pulse.C.Types.Scalar.fsti(94,12-94,39)
      (Valid
       ;; def=Pulse.C.Types.Scalar.fsti(94,12-94,39); use=Pulse.C.Types.Scalar.fsti(94,12-94,39)
       (Pulse.C.Types.Base.fractionable
        (Pulse.C.Types.Scalar.scalar_t @x0)
        (Pulse.C.Types.Scalar.scalar @x0)
        @x1)))
     ;; def=Pulse.C.Types.Scalar.fsti(95,11-95,80); use=Pulse.C.Types.Scalar.fsti(95,11-95,80)
     (=
      (Pulse.C.Types.Scalar.get_scalar_value
       @x0
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Scalar.scalar_t @x0)
        (Pulse.C.Types.Scalar.scalar @x0)
        @x1
        @x2))
      (Pulse.C.Types.Scalar.get_scalar_value @x0 @x1)))
    :pattern
     ((Pulse.C.Types.Scalar.get_scalar_value
       @x0
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Scalar.scalar_t @x0)
        (Pulse.C.Types.Scalar.scalar @x0)
        @x1
        @x2)))
    :qid lemma_Pulse.C.Types.Scalar.get_scalar_value_mk_fraction))
  :named lemma_Pulse.C.Types.Scalar.get_scalar_value_mk_fraction))
; Lemma: Pulse.C.Types.Scalar.get_scalar_value_mk_scalar
;;; Fact-ids: Name Pulse.C.Types.Scalar.get_scalar_value_mk_scalar; Namespace Pulse.C.Types.Scalar
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 @x0))
     ;; def=Pulse.C.Types.Scalar.fsti(102,2-102,44); use=Pulse.C.Types.Scalar.fsti(102,2-102,44)
     (=
      (Pulse.C.Types.Scalar.get_scalar_value @x0 (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))
      (FStar.Pervasives.Native.Some U_zero @x0 @x1)))
    :pattern ((Pulse.C.Types.Scalar.get_scalar_value @x0 (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))
    :qid lemma_Pulse.C.Types.Scalar.get_scalar_value_mk_scalar))
  :named lemma_Pulse.C.Types.Scalar.get_scalar_value_mk_scalar))
; Lemma: Pulse.C.Types.Scalar.get_scalar_value_unknown
;;; Fact-ids: Name Pulse.C.Types.Scalar.get_scalar_value_unknown; Namespace Pulse.C.Types.Scalar
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type U_zero))
     ;; def=Pulse.C.Types.Scalar.fsti(114,2-114,49); use=Pulse.C.Types.Scalar.fsti(114,2-114,49)
     (=
      (Pulse.C.Types.Scalar.get_scalar_value
       @x0
       (Pulse.C.Types.Base.unknown
        (Pulse.C.Types.Scalar.scalar_t @x0)
        (Pulse.C.Types.Scalar.scalar @x0)))
      (FStar.Pervasives.Native.None U_zero @x0)))
    :pattern
     ((Pulse.C.Types.Scalar.get_scalar_value
       @x0
       (Pulse.C.Types.Base.unknown
        (Pulse.C.Types.Scalar.scalar_t @x0)
        (Pulse.C.Types.Scalar.scalar @x0))))
    :qid lemma_Pulse.C.Types.Scalar.get_scalar_value_unknown))
  :named lemma_Pulse.C.Types.Scalar.get_scalar_value_unknown))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Scalar.get_scalar_value; Namespace Pulse.C.Types.Scalar
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(84,4-84,20); use=Pulse.C.Types.Scalar.fsti(84,4-84,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (Pulse.C.Types.Scalar.scalar_t @x0)))
     (HasType
      (Pulse.C.Types.Scalar.get_scalar_value @x0 @x1)
      (FStar.Pervasives.Native.option U_zero @x0)))
    :pattern ((Pulse.C.Types.Scalar.get_scalar_value @x0 @x1))
    :qid typing_Pulse.C.Types.Scalar.get_scalar_value))
  :named typing_Pulse.C.Types.Scalar.get_scalar_value))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (c: Pulse.C.Types.Scalar.scalar_t t)
;   (_: Prims.squash (Some? (Pulse.C.Types.Scalar.get_scalar_value c))).
;   (* - Could not prove post-condition *)
;   forall (v0: t).
;     (* - Could not prove post-condition *)
;     forall (p: PulseCore.FractionalPermission.perm) (any_result: Pulse.C.Types.Scalar.scalar_t t).
;       c == any_result ==>
;       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;           Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;           Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Scalar.get_scalar_value_some’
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
   ;; def=Pulse.C.Types.Scalar.fsti(117,0-125,31); use=Pulse.C.Types.Scalar.fsti(117,0-125,31)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Scalar.scalar_t @x0))
       (HasType
        @x2
        (Prims.squash
         (Prims.b2t
          (FStar.Pervasives.Native.uu___is_Some
           U_zero
           @x0
           (Pulse.C.Types.Scalar.get_scalar_value @x0 @x1))))))
      ;; def=Pulse.C.Types.Scalar.fsti(122,11-124,3); use=Pulse.C.Types.Scalar.fsti(122,11-124,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=Pulse.C.Types.Scalar.fsti(123,14-123,75); use=Pulse.C.Types.Scalar.fsti(123,14-123,75)
         (forall ((@x4 Term) (@x5 Term))
          (! (implies
            (and
             (HasType @x4 PulseCore.FractionalPermission.perm)
             (HasType @x5 (Pulse.C.Types.Scalar.scalar_t @x0))
             ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(123,14-123,75)
             (= @x1 @x5))
            ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(123,60-123,69)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
                ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(123,60-123,69)
                (Valid
                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(123,60-123,69)
                 (Pulse.C.Types.Base.fractionable
                  (Pulse.C.Types.Scalar.scalar_t @x0)
                  (Pulse.C.Types.Scalar.scalar @x0)
                  @x6))
                ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(123,60-123,69)
                (Valid
                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(123,60-123,69)
                 (Pulse.C.Types.Base.full
                  (Pulse.C.Types.Scalar.scalar_t @x0)
                  (Pulse.C.Types.Scalar.scalar @x0)
                  @x6))
                ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(123,14-123,75)
                (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x3) @x6))
               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(123,36-123,47)
               (or
                label_1
                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(123,36-123,47)
                (Valid
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(123,36-123,47)
                 (Pulse.C.Types.Base.fractionable
                  (Pulse.C.Types.Scalar.scalar_t @x0)
                  (Pulse.C.Types.Scalar.scalar @x0)
                  (Pulse.C.Types.Scalar.mk_scalar @x0 @x3)))))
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

; QUERY ID: (Pulse.C.Types.Scalar.get_scalar_value_some, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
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
(push) ;; push{1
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

(declare-fun Tm_refine_216f73d277c14bb481de60c9f6b0646c (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(137,19-139,62); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_216f73d277c14bb481de60c9f6b0646c))
  :named refinement_kinding_Tm_refine_216f73d277c14bb481de60c9f6b0646c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(137,19-139,62); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
       (and
        ;; def=Pulse.C.Types.Scalar.fsti(138,14-138,100); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
        (=
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x2)
          (Pulse.C.Types.Scalar.scalar @x2)
          (Pulse.C.Types.Scalar.mk_scalar @x2 @x3)
          @x4)
         (Pulse.C.Types.Base.mk_fraction
          (Pulse.C.Types.Scalar.scalar_t @x2)
          (Pulse.C.Types.Scalar.scalar @x2)
          (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
          @x6))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.unit)
            ;; def=Pulse.C.Types.Scalar.fsti(139,14-139,36); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
            (= @x3 @x5)
            ;; def=Pulse.C.Types.Scalar.fsti(139,40-139,60); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
            (= @x4 @x6))
           ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (not
            ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
            (= @x7 @x1)))
          :qid refinement_interpretation_Tm_refine_216f73d277c14bb481de60c9f6b0646c.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_216f73d277c14bb481de60c9f6b0646c))
  :named refinement_interpretation_Tm_refine_216f73d277c14bb481de60c9f6b0646c))
; haseq for Tm_refine_216f73d277c14bb481de60c9f6b0646c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(137,19-139,62); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_216f73d277c14bb481de60c9f6b0646c))
  :named haseqTm_refine_216f73d277c14bb481de60c9f6b0646c))
; v0': t -> p': perm   -> Lemma       (requires mk_fraction (scalar t) (mk_scalar v0') p' == mk_fraction (scalar t) (mk_scalar v0) p       ) (ensures v0' == v0 /\ p' == p)
(declare-fun Tm_arrow_a0641937823691c5a85c01d6ee16896c (Term Term Term) Term)
; kinding_Tm_arrow_a0641937823691c5a85c01d6ee16896c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(128,4-139,62); use=Pulse.C.Types.Scalar.fsti(129,7-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a0641937823691c5a85c01d6ee16896c))
  :named kinding_Tm_arrow_a0641937823691c5a85c01d6ee16896c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(128,4-139,62); use=Pulse.C.Types.Scalar.fsti(129,7-146,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x2 @x3 @x4)))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_a0641937823691c5a85c01d6ee16896c))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_a0641937823691c5a85c01d6ee16896c))
; interpretation_Tm_arrow_a0641937823691c5a85c01d6ee16896c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(128,4-139,62); use=Pulse.C.Types.Scalar.fsti(129,7-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x1 @x2 @x3))
     (and
      ;; def=Pulse.C.Types.Scalar.fsti(128,4-139,62); use=Pulse.C.Types.Scalar.fsti(129,7-146,31)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
          (=
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x1)
            (Pulse.C.Types.Scalar.scalar @x1)
            (Pulse.C.Types.Scalar.mk_scalar @x1 @x4)
            @x5)
           (Pulse.C.Types.Base.mk_fraction
            (Pulse.C.Types.Scalar.scalar_t @x1)
            (Pulse.C.Types.Scalar.scalar @x1)
            (Pulse.C.Types.Scalar.mk_scalar @x1 @x2)
            @x3))
          (HasType @x4 @x1)
          (HasType @x5 PulseCore.FractionalPermission.perm))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_216f73d277c14bb481de60c9f6b0646c @x1 @x4 @x5 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_a0641937823691c5a85c01d6ee16896c.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Scalar.fsti(128,4-139,62); use=Pulse.C.Types.Scalar.fsti(129,7-146,31)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_a0641937823691c5a85c01d6ee16896c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x1 @x2 @x3)))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_a0641937823691c5a85c01d6ee16896c))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_a0641937823691c5a85c01d6ee16896c))


; _: perm -> prop
(declare-fun Tm_arrow_da7a235f631ca343ea9ef08492697924 () Term)
; kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_da7a235f631ca343ea9ef08492697924 (Tm_type U_zero))
  :named kinding_Tm_arrow_da7a235f631ca343ea9ef08492697924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(130,6-130,10); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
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
 (! ;; def=Pulse.C.Types.Scalar.fsti(130,6-130,10); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_da7a235f631ca343ea9ef08492697924)
     (and
      ;; def=Pulse.C.Types.Scalar.fsti(130,6-130,10); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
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

(declare-fun Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 (Term Term Term Term) Term)
; typing_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(138,14-138,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 @x0 @x1 @x2 @x3)
     Tm_arrow_da7a235f631ca343ea9ef08492697924)
    :pattern ((Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651))
  :named typing_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651))
; interpretation_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(138,14-138,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 @x1 @x2 @x3 @x4) @x0)
     (Prims.eq2
      U_zero
      (Pulse.C.Types.Scalar.scalar_t @x1)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x2)
       @x0)
      (Pulse.C.Types.Base.mk_fraction
       (Pulse.C.Types.Scalar.scalar_t @x1)
       (Pulse.C.Types.Scalar.scalar @x1)
       (Pulse.C.Types.Scalar.mk_scalar @x1 @x3)
       @x4)))
    :pattern ((ApplyTT (Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651))
  :named interpretation_Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651))
(declare-fun Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(142,20-143,145); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9527b62927bcbc49cfbf84e118fc86a1))
  :named refinement_kinding_Tm_refine_9527b62927bcbc49cfbf84e118fc86a1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(142,20-143,145); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=Pulse.C.Types.Scalar.fsti(143,4-143,145); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (implies
            ;; def=Pulse.C.Types.Scalar.fsti(143,5-143,91); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
            (=
             (Pulse.C.Types.Base.mk_fraction
              (Pulse.C.Types.Scalar.scalar_t @x2)
              (Pulse.C.Types.Scalar.scalar @x2)
              (Pulse.C.Types.Scalar.mk_scalar @x2 @x3)
              @x4)
             (Pulse.C.Types.Base.mk_fraction
              (Pulse.C.Types.Scalar.scalar_t @x2)
              (Pulse.C.Types.Scalar.scalar @x2)
              (Pulse.C.Types.Scalar.mk_scalar @x2 @x5)
              @x6))
            ;; def=Pulse.C.Types.Scalar.fsti(143,96-143,144); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
            (and
             ;; def=Pulse.C.Types.Scalar.fsti(143,97-143,119); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
             (= @x3 @x5)
             ;; def=Pulse.C.Types.Scalar.fsti(143,123-143,143); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
             (= @x4 @x6))))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_9527b62927bcbc49cfbf84e118fc86a1.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9527b62927bcbc49cfbf84e118fc86a1))
  :named refinement_interpretation_Tm_refine_9527b62927bcbc49cfbf84e118fc86a1))
; haseq for Tm_refine_9527b62927bcbc49cfbf84e118fc86a1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(142,20-143,145); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9527b62927bcbc49cfbf84e118fc86a1))
  :named haseqTm_refine_9527b62927bcbc49cfbf84e118fc86a1))
; v0': t -> p': perm   -> Lemma     (ensures       mk_fraction (scalar t) (mk_scalar v0') p' == mk_fraction (scalar t) (mk_scalar v0) p ==>       v0' == v0 /\ p' == p)
(declare-fun Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 (Term Term Term) Term)
; kinding_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
  :named kinding_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x2 @x3 @x4)))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
; interpretation_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x1 @x2 @x3))
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 PulseCore.FractionalPermission.perm))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_9527b62927bcbc49cfbf84e118fc86a1 @x1 @x4 @x5 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x1 @x2 @x3)))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343))
; x: t -> _: perm -> prop
(declare-fun Tm_arrow_ec037761ad57ade743ac97215f8ce295 (Term) Term)
; kinding_Tm_arrow_ec037761ad57ade743ac97215f8ce295
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_ec037761ad57ade743ac97215f8ce295))
  :named kinding_Tm_arrow_ec037761ad57ade743ac97215f8ce295))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x2)))
    :qid Pulse.C.Types.Scalar_pre_typing_Tm_arrow_ec037761ad57ade743ac97215f8ce295))
  :named Pulse.C.Types.Scalar_pre_typing_Tm_arrow_ec037761ad57ade743ac97215f8ce295))
; interpretation_Tm_arrow_ec037761ad57ade743ac97215f8ce295
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x1))
     (and
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 PulseCore.FractionalPermission.perm))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_ec037761ad57ade743ac97215f8ce295.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Base.fsti(38,55-38,59); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_ec037761ad57ade743ac97215f8ce295.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x1)))
    :qid Pulse.C.Types.Scalar_interpretation_Tm_arrow_ec037761ad57ade743ac97215f8ce295))
  :named Pulse.C.Types.Scalar_interpretation_Tm_arrow_ec037761ad57ade743ac97215f8ce295))

(declare-fun Tm_abs_360a1c760251f0563379f0e2c05011d3 (Term Term Term) Term)
; typing_Tm_abs_360a1c760251f0563379f0e2c05011d3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(143,4-143,145); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_360a1c760251f0563379f0e2c05011d3 @x0 @x1 @x2)
     (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x0))
    :pattern ((Tm_abs_360a1c760251f0563379f0e2c05011d3 @x0 @x1 @x2))
    :qid typing_Tm_abs_360a1c760251f0563379f0e2c05011d3))
  :named typing_Tm_abs_360a1c760251f0563379f0e2c05011d3))
; interpretation_Tm_abs_360a1c760251f0563379f0e2c05011d3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Scalar.fsti(143,4-143,145); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_360a1c760251f0563379f0e2c05011d3 @x2 @x3 @x4) @x0) @x1)
     (Prims.l_imp
      (Prims.eq2
       U_zero
       (Pulse.C.Types.Scalar.scalar_t @x2)
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Scalar.scalar_t @x2)
        (Pulse.C.Types.Scalar.scalar @x2)
        (Pulse.C.Types.Scalar.mk_scalar @x2 @x0)
        @x1)
       (Pulse.C.Types.Base.mk_fraction
        (Pulse.C.Types.Scalar.scalar_t @x2)
        (Pulse.C.Types.Scalar.scalar @x2)
        (Pulse.C.Types.Scalar.mk_scalar @x2 @x3)
        @x4))
      (Prims.l_and
       (Prims.eq2 U_zero @x2 @x0 @x3)
       (Prims.eq2 U_zero PulseCore.FractionalPermission.perm @x1 @x4))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_360a1c760251f0563379f0e2c05011d3 @x2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_360a1c760251f0563379f0e2c05011d3))
  :named interpretation_Tm_abs_360a1c760251f0563379f0e2c05011d3))
; Encoding query formula : forall (t: Type0) (v0: t) (p: PulseCore.FractionalPermission.perm).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (v0': t).
;         (* - Could not prove post-condition *)
;         forall (p': PulseCore.FractionalPermission.perm)
;           (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;           Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;           Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v0') /\
;           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;               (p' <=. 1.0R ==>
;                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0')
;                 p' ==
;               ghost_result ==>
;               (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                   Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v0)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0')
;                 p' ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p ==>
;               v0' == v0 /\ p' == p) ==>
;           p pure_result) ==>
;       (forall (v0': t)
;           (p': PulseCore.FractionalPermission.perm)
;           (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;           Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;           Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;             (Pulse.C.Types.Scalar.mk_scalar v0') /\
;           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;               (p' <=. 1.0R ==>
;                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0')
;                 p' ==
;               ghost_result ==>
;               (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                   Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v0) /\
;                   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                       (p <=. 1.0R ==>
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result
;                       ) ==>
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0)
;                         p ==
;                       ghost_result ==>
;                       (forall (any_result: Prims.prop).
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0')
;                             p' ==
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0)
;                             p ==
;                           any_result ==>
;                           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                 ghost_result /\
;                               Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                               Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                 (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                               (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                   (p' <=. 1.0R ==>
;                                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                       ghost_result) ==>
;                                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                                     (Pulse.C.Types.Scalar.mk_scalar v0')
;                                     p' ==
;                                   ghost_result ==>
;                                   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t
;                                         )
;                                         ghost_result /\
;                                       Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t)
;                                         ghost_result ==>
;                                       Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t
;                                         )
;                                         (Pulse.C.Types.Scalar.mk_scalar v0))))))))) /\
;       (forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;           (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;               Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;               Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0') /\
;               (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                   (p' <=. 1.0R ==>
;                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v0')
;                     p' ==
;                   ghost_result ==>
;                   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                       Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                       Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0) /\
;                       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                           (p <=. 1.0R ==>
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               ghost_result) ==>
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0)
;                             p ==
;                           ghost_result ==>
;                           (forall (any_result: Prims.prop).
;                               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                                 (Pulse.C.Types.Scalar.mk_scalar v0')
;                                 p' ==
;                               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                                 p ==
;                               any_result ==>
;                               (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                     ghost_result /\
;                                   Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t)
;                                     ghost_result ==>
;                                   Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                                   Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                     (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                                   (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                       (p' <=. 1.0R ==>
;                                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar
;                                               t)
;                                           ghost_result) ==>
;                                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                                         (Pulse.C.Types.Scalar.mk_scalar v0')
;                                         p' ==
;                                       ghost_result ==>
;                                       (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar
;                                                 t)
;                                             ghost_result /\
;                                           Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t)
;                                             ghost_result ==>
;                                           Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                                           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar
;                                                 t)
;                                             (Pulse.C.Types.Scalar.mk_scalar v0))))))))) /\
;           (forall (p: Prims.pure_post Prims.unit).
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0')
;                 p' ==
;               Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                 (Pulse.C.Types.Scalar.mk_scalar v0)
;                 p /\ (forall (pure_result: Prims.unit). v0' == v0 /\ p' == p ==> p pure_result) ==>
;               (forall (any_result: t).
;                   v0 == any_result ==>
;                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v0)
;                     p ==
;                   Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                     (Pulse.C.Types.Scalar.mk_scalar v0')
;                     p' /\ (forall (pure_result: Prims.unit). v0 == v0' /\ p == p' ==> p pure_result)
;               ))) /\
;       (forall (any_result:
;           (v0': t -> p': PulseCore.FractionalPermission.perm
;               -> FStar.Pervasives.Lemma
;                   (requires
;                     Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                       (Pulse.C.Types.Scalar.mk_scalar v0')
;                       p' ==
;                     Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                       (Pulse.C.Types.Scalar.mk_scalar v0)
;                       p) (ensures v0' == v0 /\ p' == p))).
;           (forall (v0': t) (p': PulseCore.FractionalPermission.perm) (_: Prims.squash Prims.l_True).
;               (* - Could not prove post-condition *)
;               forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                 Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                 Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                   (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                 (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                     (p' <=. 1.0R ==>
;                       Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result) ==>
;                     Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                       (Pulse.C.Types.Scalar.mk_scalar v0')
;                       p' ==
;                     ghost_result ==>
;                     (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                         Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                         Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0)))) /\
;           (forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;               (forall (_: Prims.squash Prims.l_True).
;                   (* - Could not prove post-condition *)
;                   forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                     Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                       (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                     (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                         (p' <=. 1.0R ==>
;                           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                             ghost_result) ==>
;                         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0')
;                           p' ==
;                         ghost_result ==>
;                         (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               ghost_result /\
;                             Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                             Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v0)))) /\
;               (forall (p: Prims.pure_post Prims.unit).
;                   (forall (pure_result: Prims.unit).
;                       (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0')
;                           p' ==
;                         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0)
;                           p ==>
;                         v0' == v0 /\ p' == p) ==>
;                       p pure_result) ==>
;                   (forall (p': PulseCore.FractionalPermission.perm).
;                       (* - Could not prove post-condition *)
;                       forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                         Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                         Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                         Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                         (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                             (p' <=. 1.0R ==>
;                               Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                 ghost_result) ==>
;                             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v0')
;                               p' ==
;                             ghost_result ==>
;                             (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                   ghost_result /\
;                                 Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                                 Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                                 Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                                   (Pulse.C.Types.Scalar.mk_scalar v0)))) /\
;                   (forall (any_result: (_: PulseCore.FractionalPermission.perm -> Prims.prop)).
;                       (fun p' ->
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0')
;                             p' ==
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0)
;                             p) ==
;                       any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v0')
;                               p' ==
;                             Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v0)
;                               p ==>
;                             v0' == v0 /\ p' == p) ==>
;                           p pure_result)))) /\
;           (forall (any_result:
;               (v0': t -> p': PulseCore.FractionalPermission.perm
;                   -> FStar.Pervasives.Lemma
;                     (ensures
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0')
;                         p' ==
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0)
;                         p ==>
;                       v0' == v0 /\ p' == p))).
;               (forall (v0': t) (p': PulseCore.FractionalPermission.perm).
;                   (* - Could not prove post-condition *)
;                   forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t) ghost_result /\
;                     Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                     Pulse.C.Types.Scalar.mk_scalar v0' == ghost_result ==>
;                     Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                       (Pulse.C.Types.Scalar.mk_scalar v0') /\
;                     (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                         (p' <=. 1.0R ==>
;                           Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                             ghost_result) ==>
;                         Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                           (Pulse.C.Types.Scalar.mk_scalar v0')
;                           p' ==
;                         ghost_result ==>
;                         (forall (ghost_result: Pulse.C.Types.Scalar.scalar_t t).
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               ghost_result /\
;                             Pulse.C.Types.Base.full (Pulse.C.Types.Scalar.scalar t) ghost_result ==>
;                             Pulse.C.Types.Scalar.mk_scalar v0 == ghost_result ==>
;                             Pulse.C.Types.Base.fractionable (Pulse.C.Types.Scalar.scalar t)
;                               (Pulse.C.Types.Scalar.mk_scalar v0)))) /\
;               (forall (any_result: (x: t -> _: PulseCore.FractionalPermission.perm -> Prims.prop)).
;                   (fun v0' p' ->
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0')
;                         p' ==
;                       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                         (Pulse.C.Types.Scalar.mk_scalar v0)
;                         p ==>
;                       v0' == v0 /\ p' == p) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       (forall (x: t) (y: PulseCore.FractionalPermission.perm).
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar x)
;                             y ==
;                           Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.Scalar.scalar t)
;                             (Pulse.C.Types.Scalar.mk_scalar v0)
;                             p ==>
;                           x == v0 /\ y == p) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let read_prf’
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
       (HasType @x1 @x0)
       (HasType @x2 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.Scalar.fsti(136,1-146,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=Pulse.C.Types.Scalar.fsti(132,14-135,3); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
             (forall ((@x5 Term) (@x6 Term))
              (! (implies
                (and
                 (HasType @x5 PulseCore.FractionalPermission.perm)
                 (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (Pulse.C.Types.Base.fractionable
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x6))
                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                 (Valid
                  ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (Pulse.C.Types.Base.full
                   (Pulse.C.Types.Scalar.scalar_t @x0)
                   (Pulse.C.Types.Scalar.scalar @x0)
                   @x6))
                 ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                 (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x4) @x6))
                ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                (and
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(132,14-135,3)
                 (or
                  label_1
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (Pulse.C.Types.Base.fractionable
                    (Pulse.C.Types.Scalar.scalar_t @x0)
                    (Pulse.C.Types.Scalar.scalar @x0)
                    (Pulse.C.Types.Scalar.mk_scalar @x0 @x4))))
                 ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (Pulse.C.Types.Scalar.scalar_t @x0))
                     ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                     (implies
                      ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                       (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                      ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                       (Pulse.C.Types.Base.fractionable
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        @x7)))
                     ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                     (=
                      (Pulse.C.Types.Base.mk_fraction
                       (Pulse.C.Types.Scalar.scalar_t @x0)
                       (Pulse.C.Types.Scalar.scalar @x0)
                       (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                       @x5)
                      @x7))
                    ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                        ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                        (Valid
                         ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                         (Pulse.C.Types.Base.fractionable
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          @x8))
                        ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                        (Valid
                         ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                         (Pulse.C.Types.Base.full
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          @x8))
                        ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                        (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x8))
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(132,14-135,3)
                       (or
                        label_2
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                        (Valid
                         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                         (Pulse.C.Types.Base.fractionable
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                      :qid @query.5)))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               ;; def=Pulse.C.Types.Scalar.fsti(132,2-135,4); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (forall ((@x5 Term) (@x6 Term))
                (! (implies
                  (and
                   (HasType @x5 @x0)
                   (HasType @x6 PulseCore.FractionalPermission.perm)
                   ;; def=Pulse.C.Types.Scalar.fsti(132,78-132,162); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (=
                    (Pulse.C.Types.Base.mk_fraction
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                     @x6)
                    (Pulse.C.Types.Base.mk_fraction
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                     @x2)))
                  ;; def=Pulse.C.Types.Scalar.fsti(132,167-135,3); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (and
                   ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (or
                    label_4
                    ;; def=Pulse.C.Types.Scalar.fsti(133,4-133,13); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                    (= @x5 @x1))
                   ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (or
                    label_5
                    ;; def=Pulse.C.Types.Scalar.fsti(134,4-134,11); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                    (= @x6 @x2))))
                 :qid @query.8)))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
          (and
           ;; def=Pulse.C.Types.Scalar.fsti(136,1-146,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (forall ((@x4 Term) (@x5 Term) (@x6 Term))
            (! (implies
              (and
               (HasType @x4 @x0)
               (HasType @x5 PulseCore.FractionalPermission.perm)
               (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
               ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(138,39-138,48)
               (Valid
                ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(138,39-138,48)
                (Pulse.C.Types.Base.fractionable
                 (Pulse.C.Types.Scalar.scalar_t @x0)
                 (Pulse.C.Types.Scalar.scalar @x0)
                 @x6))
               ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(138,39-138,48)
               (Valid
                ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(138,39-138,48)
                (Pulse.C.Types.Base.full
                 (Pulse.C.Types.Scalar.scalar_t @x0)
                 (Pulse.C.Types.Scalar.scalar @x0)
                 @x6))
               ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x4) @x6))
              ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
              (and
               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
               (or
                label_6
                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                (Valid
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                 (Pulse.C.Types.Base.fractionable
                  (Pulse.C.Types.Scalar.scalar_t @x0)
                  (Pulse.C.Types.Scalar.scalar @x0)
                  (Pulse.C.Types.Scalar.mk_scalar @x0 @x4))))
               ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (Pulse.C.Types.Scalar.scalar_t @x0))
                   ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                   (implies
                    ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                    (Valid
                     ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                     (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                    ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                    (Valid
                     ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(138,15-138,26)
                     (Pulse.C.Types.Base.fractionable
                      (Pulse.C.Types.Scalar.scalar_t @x0)
                      (Pulse.C.Types.Scalar.scalar @x0)
                      @x7)))
                   ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (=
                    (Pulse.C.Types.Base.mk_fraction
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                     @x5)
                    @x7))
                  ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(138,84-138,93)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                      ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(138,84-138,93)
                      (Valid
                       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(138,84-138,93)
                       (Pulse.C.Types.Base.fractionable
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        @x8))
                      ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(138,84-138,93)
                      (Valid
                       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(138,84-138,93)
                       (Pulse.C.Types.Base.full
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        @x8))
                      ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                      (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x8))
                     ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                     (and
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                      (or
                       label_7
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                       (Valid
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                        (Pulse.C.Types.Base.fractionable
                         (Pulse.C.Types.Scalar.scalar_t @x0)
                         (Pulse.C.Types.Scalar.scalar @x0)
                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
                      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                          ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                          (implies
                           ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                            (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
                           ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(138,60-138,71)
                            (Pulse.C.Types.Base.fractionable
                             (Pulse.C.Types.Scalar.scalar_t @x0)
                             (Pulse.C.Types.Scalar.scalar @x0)
                             @x9)))
                          ;; def=Prims.fst(160,48-160,49); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                          (=
                           (Pulse.C.Types.Base.mk_fraction
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                            @x2)
                           @x9))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.prop)
                             ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                             (=
                              (Prims.eq2
                               U_zero
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                                @x5)
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                                @x2))
                              @x10))
                            ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 (Pulse.C.Types.Scalar.scalar_t @x0))
                                ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                (Valid
                                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                 (Pulse.C.Types.Base.fractionable
                                  (Pulse.C.Types.Scalar.scalar_t @x0)
                                  (Pulse.C.Types.Scalar.scalar @x0)
                                  @x11))
                                ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                (Valid
                                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                 (Pulse.C.Types.Base.full
                                  (Pulse.C.Types.Scalar.scalar_t @x0)
                                  (Pulse.C.Types.Scalar.scalar @x0)
                                  @x11))
                                ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x4) @x11))
                               ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                               (and
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                (or
                                 label_8
                                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                 (Valid
                                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                  (Pulse.C.Types.Base.fractionable
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   (Pulse.C.Types.Scalar.mk_scalar @x0 @x4))))
                                ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType @x12 (Pulse.C.Types.Scalar.scalar_t @x0))
                                    ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                    (implies
                                     ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                      (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                                     ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                      (Pulse.C.Types.Base.fractionable
                                       (Pulse.C.Types.Scalar.scalar_t @x0)
                                       (Pulse.C.Types.Scalar.scalar @x0)
                                       @x12)))
                                    ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                    (=
                                     (Pulse.C.Types.Base.mk_fraction
                                      (Pulse.C.Types.Scalar.scalar_t @x0)
                                      (Pulse.C.Types.Scalar.scalar @x0)
                                      (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                                      @x5)
                                     @x12))
                                   ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 (Pulse.C.Types.Scalar.scalar_t @x0))
                                       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                       (Valid
                                        ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                        (Pulse.C.Types.Base.fractionable
                                         (Pulse.C.Types.Scalar.scalar_t @x0)
                                         (Pulse.C.Types.Scalar.scalar @x0)
                                         @x13))
                                       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                       (Valid
                                        ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                        (Pulse.C.Types.Base.full
                                         (Pulse.C.Types.Scalar.scalar_t @x0)
                                         (Pulse.C.Types.Scalar.scalar @x0)
                                         @x13))
                                       ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                       (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x13))
                                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                      (or
                                       label_9
                                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                       (Valid
                                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(139,13-139,61)
                                        (Pulse.C.Types.Base.fractionable
                                         (Pulse.C.Types.Scalar.scalar_t @x0)
                                         (Pulse.C.Types.Scalar.scalar @x0)
                                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                                     :qid @query.16)))
                                  :qid @query.15))))
                              :qid @query.14)))
                           :qid @query.13)))
                        :qid @query.12))))
                    :qid @query.11)))
                 :qid @query.10))))
             :qid @query.9))
           ;; def=Pulse.C.Types.Scalar.fsti(136,1-146,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (forall ((@x4 Term) (@x5 Term))
            (! (implies
              (and (HasType @x4 @x0) (HasType @x5 PulseCore.FractionalPermission.perm))
              ;; def=Prims.fst(373,4-453,100); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
              (and
               ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Pulse.C.Types.Scalar.scalar_t @x0))
                   ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (Valid
                    ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                    (Pulse.C.Types.Base.fractionable
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     @x6))
                   ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (Valid
                    ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                    (Pulse.C.Types.Base.full
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     @x6))
                   ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x4) @x6))
                  ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                  (and
                   ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (or
                    label_10
                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                    (Valid
                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                     (Pulse.C.Types.Base.fractionable
                      (Pulse.C.Types.Scalar.scalar_t @x0)
                      (Pulse.C.Types.Scalar.scalar @x0)
                      (Pulse.C.Types.Scalar.mk_scalar @x0 @x4))))
                   ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Pulse.C.Types.Scalar.scalar_t @x0))
                       ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (implies
                        ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                        (Valid
                         ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                         (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                        ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                        (Valid
                         ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                         (Pulse.C.Types.Base.fractionable
                          (Pulse.C.Types.Scalar.scalar_t @x0)
                          (Pulse.C.Types.Scalar.scalar @x0)
                          @x7)))
                       ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (=
                        (Pulse.C.Types.Base.mk_fraction
                         (Pulse.C.Types.Scalar.scalar_t @x0)
                         (Pulse.C.Types.Scalar.scalar @x0)
                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                         @x5)
                        @x7))
                      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                           (Pulse.C.Types.Base.fractionable
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                           (Pulse.C.Types.Base.full
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                          (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x8))
                         ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                         (and
                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                          (or
                           label_11
                           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                            (Pulse.C.Types.Base.fractionable
                             (Pulse.C.Types.Scalar.scalar_t @x0)
                             (Pulse.C.Types.Scalar.scalar @x0)
                             (Pulse.C.Types.Scalar.mk_scalar @x0 @x1))))
                          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                              ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                              (implies
                               ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
                               ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 @x9)))
                              ;; def=Prims.fst(160,48-160,49); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                              (=
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                                @x2)
                               @x9))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.prop)
                                 ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                 (=
                                  (Prims.eq2
                                   U_zero
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Base.mk_fraction
                                    (Pulse.C.Types.Scalar.scalar_t @x0)
                                    (Pulse.C.Types.Scalar.scalar @x0)
                                    (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                                    @x5)
                                   (Pulse.C.Types.Base.mk_fraction
                                    (Pulse.C.Types.Scalar.scalar_t @x0)
                                    (Pulse.C.Types.Scalar.scalar @x0)
                                    (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                                    @x2))
                                  @x10))
                                ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (Pulse.C.Types.Scalar.scalar_t @x0))
                                    ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                    (Valid
                                     ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                     (Pulse.C.Types.Base.fractionable
                                      (Pulse.C.Types.Scalar.scalar_t @x0)
                                      (Pulse.C.Types.Scalar.scalar @x0)
                                      @x11))
                                    ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                    (Valid
                                     ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                     (Pulse.C.Types.Base.full
                                      (Pulse.C.Types.Scalar.scalar_t @x0)
                                      (Pulse.C.Types.Scalar.scalar @x0)
                                      @x11))
                                    ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                    (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x4) @x11))
                                   ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                   (and
                                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                    (or
                                     label_12
                                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                      (Pulse.C.Types.Base.fractionable
                                       (Pulse.C.Types.Scalar.scalar_t @x0)
                                       (Pulse.C.Types.Scalar.scalar @x0)
                                       (Pulse.C.Types.Scalar.mk_scalar @x0 @x4))))
                                    ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 (Pulse.C.Types.Scalar.scalar_t @x0))
                                        ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                        (implies
                                         ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                         (Valid
                                          ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                          (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                                         ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                         (Valid
                                          ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                          (Pulse.C.Types.Base.fractionable
                                           (Pulse.C.Types.Scalar.scalar_t @x0)
                                           (Pulse.C.Types.Scalar.scalar @x0)
                                           @x12)))
                                        ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                        (=
                                         (Pulse.C.Types.Base.mk_fraction
                                          (Pulse.C.Types.Scalar.scalar_t @x0)
                                          (Pulse.C.Types.Scalar.scalar @x0)
                                          (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                                          @x5)
                                         @x12))
                                       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType @x13 (Pulse.C.Types.Scalar.scalar_t @x0))
                                           ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                           (Valid
                                            ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                            (Pulse.C.Types.Base.fractionable
                                             (Pulse.C.Types.Scalar.scalar_t @x0)
                                             (Pulse.C.Types.Scalar.scalar @x0)
                                             @x13))
                                           ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                           (Valid
                                            ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                            (Pulse.C.Types.Base.full
                                             (Pulse.C.Types.Scalar.scalar_t @x0)
                                             (Pulse.C.Types.Scalar.scalar @x0)
                                             @x13))
                                           ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                           (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x13))
                                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                          (or
                                           label_13
                                           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                           (Valid
                                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                                            (Pulse.C.Types.Base.fractionable
                                             (Pulse.C.Types.Scalar.scalar_t @x0)
                                             (Pulse.C.Types.Scalar.scalar @x0)
                                             (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                                         :qid @query.25)))
                                      :qid @query.24))))
                                  :qid @query.23)))
                               :qid @query.22)))
                            :qid @query.21))))
                        :qid @query.20)))
                     :qid @query.19))))
                 :qid @query.18))
               ;; def=Prims.fst(373,4-373,44); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Pulse.C.Types.Scalar.fsti(138,14-138,100); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (=
                    (Pulse.C.Types.Base.mk_fraction
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                     @x5)
                    (Pulse.C.Types.Base.mk_fraction
                     (Pulse.C.Types.Scalar.scalar_t @x0)
                     (Pulse.C.Types.Scalar.scalar @x0)
                     (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                     @x2))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (or label_14 (HasType @x7 Prims.unit))
                       ;; def=Pulse.C.Types.Scalar.fsti(139,14-139,36); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (or
                        label_15
                        ;; def=Pulse.C.Types.Scalar.fsti(139,14-139,36); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                        (= @x4 @x1))
                       ;; def=Pulse.C.Types.Scalar.fsti(139,40-139,60); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (or
                        label_16
                        ;; def=Pulse.C.Types.Scalar.fsti(139,40-139,60); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                        (= @x5 @x2)))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (ApplyTT @x6 @x7)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                        (ApplyTT @x6 @x7)))
                     :qid @query.27)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 @x0)
                      ;; def=Pulse.C.Types.Scalar.fsti(44,3-140,35); use=Pulse.C.Types.Scalar.fsti(140,4-140,44)
                      (= @x1 @x7))
                     ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                     (and
                      ;; def=Pulse.C.Types.Scalar.fsti(47,12-47,98); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                      (or
                       label_17
                       ;; def=Pulse.C.Types.Scalar.fsti(47,12-47,98); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                       (=
                        (Pulse.C.Types.Base.mk_fraction
                         (Pulse.C.Types.Scalar.scalar_t @x0)
                         (Pulse.C.Types.Scalar.scalar @x0)
                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                         @x2)
                        (Pulse.C.Types.Base.mk_fraction
                         (Pulse.C.Types.Scalar.scalar_t @x0)
                         (Pulse.C.Types.Scalar.scalar @x0)
                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x4)
                         @x5)))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.unit)
                          ;; def=Pulse.C.Types.Scalar.fsti(48,12-48,20); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                          (= @x1 @x4)
                          ;; def=Pulse.C.Types.Scalar.fsti(48,24-48,32); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                          (= @x2 @x5))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(140,4-140,17)
                          (ApplyTT @x6 @x8)))
                        :qid @query.29))))
                    :qid @query.28)))
                 :qid @query.26))))
             :qid @query.17))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_arrow_a0641937823691c5a85c01d6ee16896c @x0 @x1 @x2))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
              (and
               ;; def=Pulse.C.Types.Scalar.fsti(141,4-146,31); use=Pulse.C.Types.Scalar.fsti(141,4-146,31)
               (forall ((@x5 Term) (@x6 Term) (@x7 Term))
                (! (implies
                  (and
                   (HasType @x5 @x0)
                   (HasType @x6 PulseCore.FractionalPermission.perm)
                   (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
                  ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(143,30-143,39)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                      ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(143,30-143,39)
                      (Valid
                       ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(143,30-143,39)
                       (Pulse.C.Types.Base.fractionable
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        @x8))
                      ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(143,30-143,39)
                      (Valid
                       ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(143,30-143,39)
                       (Pulse.C.Types.Base.full
                        (Pulse.C.Types.Scalar.scalar_t @x0)
                        (Pulse.C.Types.Scalar.scalar @x0)
                        @x8))
                      ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(143,4-143,145)
                      (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x5) @x8))
                     ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                     (and
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                      (or
                       label_18
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                       (Valid
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                        (Pulse.C.Types.Base.fractionable
                         (Pulse.C.Types.Scalar.scalar_t @x0)
                         (Pulse.C.Types.Scalar.scalar @x0)
                         (Pulse.C.Types.Scalar.mk_scalar @x0 @x5))))
                      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                          ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                          (implies
                           ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                            (FStar.Real.op_Less_Equals_Dot @x6 (BoxReal 1.0)))
                           ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(143,6-143,17)
                            (Pulse.C.Types.Base.fractionable
                             (Pulse.C.Types.Scalar.scalar_t @x0)
                             (Pulse.C.Types.Scalar.scalar @x0)
                             @x9)))
                          ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(143,4-143,145)
                          (=
                           (Pulse.C.Types.Base.mk_fraction
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                            @x6)
                           @x9))
                         ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(143,75-143,84)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 (Pulse.C.Types.Scalar.scalar_t @x0))
                             ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(143,75-143,84)
                             (Valid
                              ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(143,75-143,84)
                              (Pulse.C.Types.Base.fractionable
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               @x10))
                             ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(143,75-143,84)
                             (Valid
                              ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(143,75-143,84)
                              (Pulse.C.Types.Base.full
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               @x10))
                             ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(143,4-143,145)
                             (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x10))
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,51-143,62)
                            (or
                             label_19
                             ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,51-143,62)
                             (Valid
                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,51-143,62)
                              (Pulse.C.Types.Base.fractionable
                               (Pulse.C.Types.Scalar.scalar_t @x0)
                               (Pulse.C.Types.Scalar.scalar @x0)
                               (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                           :qid @query.34)))
                        :qid @query.33))))
                    :qid @query.32)))
                 :qid @query.31))
               ;; def=Pulse.C.Types.Scalar.fsti(136,1-146,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (forall ((@x5 Term) (@x6 Term))
                (! (implies
                  (and (HasType @x5 @x0) (HasType @x6 PulseCore.FractionalPermission.perm))
                  ;; def=Prims.fst(373,4-373,44); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (and
                   ;; def=Pulse.C.Types.Scalar.fsti(144,4-144,40); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
                      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (Pulse.C.Types.Base.fractionable
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (Pulse.C.Types.Base.full
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                          (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x5) @x8))
                         ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                         (and
                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,4-143,145)
                          (or
                           label_20
                           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                            (Pulse.C.Types.Base.fractionable
                             (Pulse.C.Types.Scalar.scalar_t @x0)
                             (Pulse.C.Types.Scalar.scalar @x0)
                             (Pulse.C.Types.Scalar.mk_scalar @x0 @x5))))
                          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                              ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                              (implies
                               ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                (FStar.Real.op_Less_Equals_Dot @x6 (BoxReal 1.0)))
                               ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 @x9)))
                              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                              (=
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                                @x6)
                               @x9))
                             ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 (Pulse.C.Types.Scalar.scalar_t @x0))
                                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                 (Valid
                                  ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                  (Pulse.C.Types.Base.fractionable
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   @x10))
                                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                 (Valid
                                  ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                  (Pulse.C.Types.Base.full
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   @x10))
                                 ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                 (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x10))
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(143,4-143,145)
                                (or
                                 label_21
                                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                 (Valid
                                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                                  (Pulse.C.Types.Base.fractionable
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                               :qid @query.39)))
                            :qid @query.38))))
                        :qid @query.37)))
                     :qid @query.36))
                   ;; def=Prims.fst(373,4-373,44); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (or label_22 (HasType @x8 Prims.unit))
                           (implies
                            ;; def=Pulse.C.Types.Scalar.fsti(143,5-143,91); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                            (=
                             (Pulse.C.Types.Base.mk_fraction
                              (Pulse.C.Types.Scalar.scalar_t @x0)
                              (Pulse.C.Types.Scalar.scalar @x0)
                              (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                              @x6)
                             (Pulse.C.Types.Base.mk_fraction
                              (Pulse.C.Types.Scalar.scalar_t @x0)
                              (Pulse.C.Types.Scalar.scalar @x0)
                              (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                              @x2))
                            ;; def=Pulse.C.Types.Scalar.fsti(143,96-143,144); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                            (and
                             ;; def=Pulse.C.Types.Scalar.fsti(143,97-143,119); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                             (or
                              label_23
                              ;; def=Pulse.C.Types.Scalar.fsti(143,97-143,119); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                              (= @x5 @x1))
                             ;; def=Pulse.C.Types.Scalar.fsti(143,123-143,143); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                             (or
                              label_24
                              ;; def=Pulse.C.Types.Scalar.fsti(143,123-143,143); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                              (= @x6 @x2)))))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (ApplyTT @x7 @x8)))
                         :pattern
                          (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                            (ApplyTT @x7 @x8)))
                         :qid @query.41)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                      (and
                       ;; def=Pulse.C.Types.Scalar.fsti(144,4-144,40); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 PulseCore.FractionalPermission.perm)
                          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                              ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                              (Valid
                               ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                               (Pulse.C.Types.Base.fractionable
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                @x9))
                              ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                              (Valid
                               ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                               (Pulse.C.Types.Base.full
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                @x9))
                              ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                              (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x5) @x9))
                             ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                             (and
                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                              (or
                               label_25
                               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x5))))
                              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 (Pulse.C.Types.Scalar.scalar_t @x0))
                                  ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                  (implies
                                   ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                   (Valid
                                    ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                    (FStar.Real.op_Less_Equals_Dot @x8 (BoxReal 1.0)))
                                   ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                   (Valid
                                    ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                    (Pulse.C.Types.Base.fractionable
                                     (Pulse.C.Types.Scalar.scalar_t @x0)
                                     (Pulse.C.Types.Scalar.scalar @x0)
                                     @x10)))
                                  ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                  (=
                                   (Pulse.C.Types.Base.mk_fraction
                                    (Pulse.C.Types.Scalar.scalar_t @x0)
                                    (Pulse.C.Types.Scalar.scalar @x0)
                                    (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                                    @x8)
                                   @x10))
                                 ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 (Pulse.C.Types.Scalar.scalar_t @x0))
                                     ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                     (Valid
                                      ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                      (Pulse.C.Types.Base.fractionable
                                       (Pulse.C.Types.Scalar.scalar_t @x0)
                                       (Pulse.C.Types.Scalar.scalar @x0)
                                       @x11))
                                     ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                     (Valid
                                      ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                      (Pulse.C.Types.Base.full
                                       (Pulse.C.Types.Scalar.scalar_t @x0)
                                       (Pulse.C.Types.Scalar.scalar @x0)
                                       @x11))
                                     ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                     (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x11))
                                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                    (or
                                     label_26
                                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(144,29-144,32)
                                      (Pulse.C.Types.Base.fractionable
                                       (Pulse.C.Types.Scalar.scalar_t @x0)
                                       (Pulse.C.Types.Scalar.scalar @x0)
                                       (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                                   :qid @query.45)))
                                :qid @query.44))))
                            :qid @query.43)))
                         :qid @query.42))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Tm_arrow_da7a235f631ca343ea9ef08492697924)
                           ;; def=FStar.Classical.fsti(49,8-49,9); use=Pulse.C.Types.Scalar.fsti(144,4-144,40)
                           (= (Tm_abs_80c6e9c248e40a1160f5b6e2b5cc4651 @x0 @x5 @x1 @x2) @x8))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.unit)
                              ;; def=FStar.Classical.fsti(52,12-52,25); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                              (implies
                               ;; def=Pulse.C.Types.Scalar.fsti(138,14-138,100); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                               (=
                                (Pulse.C.Types.Base.mk_fraction
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x5)
                                 @x6)
                                (Pulse.C.Types.Base.mk_fraction
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                                 @x2))
                               ;; def=Pulse.C.Types.Scalar.fsti(139,13-139,61); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                               (and
                                ;; def=Pulse.C.Types.Scalar.fsti(139,14-139,36); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                                (= @x5 @x1)
                                ;; def=Pulse.C.Types.Scalar.fsti(139,40-139,60); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                                (= @x6 @x2))))
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(144,14-144,27)
                              (ApplyTT @x7 @x9)))
                            :qid @query.47)))
                         :qid @query.46))))
                     :qid @query.40))))
                 :qid @query.35))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_arrow_c2aeeaa9d72fc2d27a190501e9c55343 @x0 @x1 @x2))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                  (and
                   ;; def=Pulse.C.Types.Scalar.fsti(136,1-146,31); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (forall ((@x6 Term) (@x7 Term))
                    (! (implies
                      (and (HasType @x6 @x0) (HasType @x7 PulseCore.FractionalPermission.perm))
                      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (Pulse.C.Types.Scalar.scalar_t @x0))
                          ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                           (Pulse.C.Types.Base.fractionable
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                          (Valid
                           ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                           (Pulse.C.Types.Base.full
                            (Pulse.C.Types.Scalar.scalar_t @x0)
                            (Pulse.C.Types.Scalar.scalar @x0)
                            @x8))
                          ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                          (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x6) @x8))
                         ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                         (and
                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                          (or
                           label_27
                           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                           (Valid
                            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                            (Pulse.C.Types.Base.fractionable
                             (Pulse.C.Types.Scalar.scalar_t @x0)
                             (Pulse.C.Types.Scalar.scalar @x0)
                             (Pulse.C.Types.Scalar.mk_scalar @x0 @x6))))
                          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 (Pulse.C.Types.Scalar.scalar_t @x0))
                              ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                              (implies
                               ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                (FStar.Real.op_Less_Equals_Dot @x7 (BoxReal 1.0)))
                               ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                               (Valid
                                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                (Pulse.C.Types.Base.fractionable
                                 (Pulse.C.Types.Scalar.scalar_t @x0)
                                 (Pulse.C.Types.Scalar.scalar @x0)
                                 @x9)))
                              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                              (=
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x6)
                                @x7)
                               @x9))
                             ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 (Pulse.C.Types.Scalar.scalar_t @x0))
                                 ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                 (Valid
                                  ;; def=Pulse.C.Types.Scalar.fsti(30,4-30,29); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                  (Pulse.C.Types.Base.fractionable
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   @x10))
                                 ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                 (Valid
                                  ;; def=Pulse.C.Types.Scalar.fsti(31,4-31,21); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                  (Pulse.C.Types.Base.full
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   @x10))
                                 ;; def=Pulse.C.Types.Base.fsti(38,45-38,46); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                 (= (Pulse.C.Types.Scalar.mk_scalar @x0 @x1) @x10))
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                (or
                                 label_28
                                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                 (Valid
                                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Scalar.fsti(146,27-146,31)
                                  (Pulse.C.Types.Base.fractionable
                                   (Pulse.C.Types.Scalar.scalar_t @x0)
                                   (Pulse.C.Types.Scalar.scalar @x0)
                                   (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)))))
                               :qid @query.52)))
                            :qid @query.51))))
                        :qid @query.50)))
                     :qid @query.49))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Tm_arrow_ec037761ad57ade743ac97215f8ce295 @x0))
                       ;; def=FStar.Classical.fsti(231,8-231,9); use=Pulse.C.Types.Scalar.fsti(136,1-146,31)
                       (= (Tm_abs_360a1c760251f0563379f0e2c05011d3 @x0 @x1 @x2) @x6))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.unit)
                          ;; def=FStar.Classical.fsti(233,12-233,43); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                          (forall ((@x8 Term) (@x9 Term))
                           (! (implies
                             (and
                              (HasType @x8 @x0)
                              (HasType @x9 PulseCore.FractionalPermission.perm)
                              ;; def=Pulse.C.Types.Scalar.fsti(143,5-143,91); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                              (=
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x8)
                                @x9)
                               (Pulse.C.Types.Base.mk_fraction
                                (Pulse.C.Types.Scalar.scalar_t @x0)
                                (Pulse.C.Types.Scalar.scalar @x0)
                                (Pulse.C.Types.Scalar.mk_scalar @x0 @x1)
                                @x2)))
                             ;; def=Pulse.C.Types.Scalar.fsti(143,96-143,144); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                             (and
                              ;; def=Pulse.C.Types.Scalar.fsti(143,97-143,119); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                              (= @x8 @x1)
                              ;; def=Pulse.C.Types.Scalar.fsti(143,123-143,143); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                              (= @x9 @x2)))
                            :qid @query.55)))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.Scalar.fsti(146,12-146,26)
                          (ApplyTT @x3 @x7)))
                        :qid @query.54)))
                     :qid @query.53))))
                 :qid @query.48))))
             :qid @query.30))))
         :qid @query.6))))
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

; QUERY ID: (Pulse.C.Types.Scalar.read_prf, 1)
; STATUS: unsat
