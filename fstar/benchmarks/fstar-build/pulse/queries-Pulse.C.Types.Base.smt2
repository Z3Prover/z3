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
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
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
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (x: t)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable td x)).
;   (* - Could not prove post-condition *) Pulse.C.Types.Base.fractionable td x
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_full’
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
   ;; def=Pulse.C.Types.Base.fsti(42,0-45,34); use=Pulse.C.Types.Base.fsti(42,0-45,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 @x0)
       (HasType @x3 (Prims.squash (Pulse.C.Types.Base.fractionable @x0 @x1 @x2))))
      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(44,12-44,23)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(44,12-44,23)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(44,12-44,23)
        (Pulse.C.Types.Base.fractionable @x0 @x1 @x2))))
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

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_full, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Star_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.prod_perm (Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_a430dda860e969b214d82d7c1c550136 (Term Term) Term)
(declare-fun Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf (Term Term Term) Term)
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
; haseq for Tm_refine_a430dda860e969b214d82d7c1c550136
;;; Fact-ids: Name Pulse.C.Types.Base.prod_perm; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(22,35-22,39); use=Pulse.C.Types.Base.fsti(22,35-22,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a430dda860e969b214d82d7c1c550136 @x0 @x1)))
     (Valid (Prims.hasEq U_zero PulseCore.FractionalPermission.perm)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a430dda860e969b214d82d7c1c550136 @x0 @x1))))
    :qid haseqTm_refine_a430dda860e969b214d82d7c1c550136))
  :named haseqTm_refine_a430dda860e969b214d82d7c1c550136))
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
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal (* (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Star_Dot))
  :named primitive_FStar.Real.op_Star_Dot))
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
;;; Fact-ids: Name Pulse.C.Types.Base.prod_perm; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(22,35-22,39); use=Pulse.C.Types.Base.fsti(22,35-22,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a430dda860e969b214d82d7c1c550136 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.FractionalPermission.perm)
      ;; def=Pulse.C.Types.Base.fsti(25,4-26,15); use=Pulse.C.Types.Base.fsti(25,4-26,15)
      (implies
       ;; def=Pulse.C.Types.Base.fsti(25,5-25,33); use=Pulse.C.Types.Base.fsti(25,5-25,33)
       (and
        ;; def=Pulse.C.Types.Base.fsti(25,6-25,17); use=Pulse.C.Types.Base.fsti(25,6-25,17)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(25,6-25,17); use=Pulse.C.Types.Base.fsti(25,6-25,17)
         (FStar.Real.op_Less_Equals_Dot @x2 (BoxReal 1.0)))
        ;; def=Pulse.C.Types.Base.fsti(25,21-25,32); use=Pulse.C.Types.Base.fsti(25,21-25,32)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(25,21-25,32); use=Pulse.C.Types.Base.fsti(25,21-25,32)
         (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0))))
       ;; def=Pulse.C.Types.Base.fsti(26,4-26,14); use=Pulse.C.Types.Base.fsti(26,4-26,14)
       (Valid
        ;; def=Pulse.C.Types.Base.fsti(26,4-26,14); use=Pulse.C.Types.Base.fsti(26,4-26,14)
        (FStar.Real.op_Less_Equals_Dot @x1 (BoxReal 1.0))))
      ;; def=Pulse.C.Types.Base.fsti(27,4-27,42); use=Pulse.C.Types.Base.fsti(27,4-27,42)
      (= @x1 (FStar.Real.op_Star_Dot @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a430dda860e969b214d82d7c1c550136 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a430dda860e969b214d82d7c1c550136))
  :named refinement_interpretation_Tm_refine_a430dda860e969b214d82d7c1c550136))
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
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.prod_perm; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(22,35-22,39); use=Pulse.C.Types.Base.fsti(22,35-22,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a430dda860e969b214d82d7c1c550136 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a430dda860e969b214d82d7c1c550136 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a430dda860e969b214d82d7c1c550136))
  :named refinement_kinding_Tm_refine_a430dda860e969b214d82d7c1c550136))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Base.mk_fraction; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(38,18-38,19); use=Pulse.C.Types.Base.fsti(38,69-38,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
  :named refinement_kinding_Tm_refine_ae9c72d8d33f30409e4fb27ace9bcccf))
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
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Star_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Star_Dot))
  :named typing_FStar.Real.op_Star_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name Pulse.C.Types.Base.prod_perm; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(22,4-22,13); use=Pulse.C.Types.Base.fsti(22,4-22,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.FractionalPermission.perm)
      (HasType @x1 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.C.Types.Base.prod_perm @x0 @x1)
      (Tm_refine_a430dda860e969b214d82d7c1c550136 @x0 @x1)))
    :pattern ((Pulse.C.Types.Base.prod_perm @x0 @x1))
    :qid typing_Pulse.C.Types.Base.prod_perm))
  :named typing_Pulse.C.Types.Base.prod_perm))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_635fe82e4b9280e8b71c67137ed9be4c (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(48,12-48,61); use=Pulse.C.Types.Base.fsti(47,75-47,80)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_635fe82e4b9280e8b71c67137ed9be4c))
  :named refinement_kinding_Tm_refine_635fe82e4b9280e8b71c67137ed9be4c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(48,12-48,61); use=Pulse.C.Types.Base.fsti(47,75-47,80)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(48,13-48,30); use=Pulse.C.Types.Base.fsti(47,75-47,80)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(48,13-48,30); use=Pulse.C.Types.Base.fsti(47,75-47,80)
       (Pulse.C.Types.Base.fractionable @x2 @x3 @x4))
      ;; def=Pulse.C.Types.Base.fsti(48,34-48,45); use=Pulse.C.Types.Base.fsti(47,75-47,80)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(48,34-48,45); use=Pulse.C.Types.Base.fsti(47,75-47,80)
       (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
      ;; def=Pulse.C.Types.Base.fsti(48,49-48,60); use=Pulse.C.Types.Base.fsti(47,75-47,80)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(48,49-48,60); use=Pulse.C.Types.Base.fsti(47,75-47,80)
       (FStar.Real.op_Less_Equals_Dot @x6 (BoxReal 1.0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_635fe82e4b9280e8b71c67137ed9be4c))
  :named refinement_interpretation_Tm_refine_635fe82e4b9280e8b71c67137ed9be4c))
; haseq for Tm_refine_635fe82e4b9280e8b71c67137ed9be4c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(48,12-48,61); use=Pulse.C.Types.Base.fsti(47,75-47,80)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_635fe82e4b9280e8b71c67137ed9be4c))
  :named haseqTm_refine_635fe82e4b9280e8b71c67137ed9be4c))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (x: t)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable td x /\ p1 <=. 1.0R /\ p2 <=. 1.0R)).
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable td x /\
;   (forall (ghost_result: t).
;       (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction td x p1 == ghost_result ==>
;       Pulse.C.Types.Base.fractionable td (Pulse.C.Types.Base.mk_fraction td x p1) /\
;       (forall (ghost_result: t).
;           (p2 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;           Pulse.C.Types.Base.mk_fraction td (Pulse.C.Types.Base.mk_fraction td x p1) p2 ==
;           ghost_result ==>
;           (forall (pure_result: PulseCore.FractionalPermission.perm).
;               (p1 <=. 1.0R /\ p2 <=. 1.0R ==> pure_result <=. 1.0R) /\ pure_result == p1 *. p2 ==>
;               Pulse.C.Types.Base.prod_perm p1 p2 == pure_result ==>
;               Pulse.C.Types.Base.fractionable td x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_compose’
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
   ;; def=Pulse.C.Types.Base.fsti(47,0-49,93); use=Pulse.C.Types.Base.fsti(47,0-49,93)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 (Tm_refine_635fe82e4b9280e8b71c67137ed9be4c @x0 @x1 @x2 @x3 @x4)))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(49,28-49,39)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,28-49,39)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,28-49,39)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,28-49,39)
         (Pulse.C.Types.Base.fractionable @x0 @x1 @x2)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(49,28-49,39)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(49,28-49,39)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(49,28-49,39)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(49,28-49,39)
             (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(49,28-49,39)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(49,28-49,39)
             (Pulse.C.Types.Base.fractionable @x0 @x1 @x6)))
           ;; def=Pulse.C.Types.Base.fsti(38,45-49,48); use=Pulse.C.Types.Base.fsti(49,11-49,92)
           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3) @x6))
          ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(49,12-49,23)
          (and
           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,12-49,23)
           (or
            label_2
            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,12-49,23)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,12-49,23)
             (Pulse.C.Types.Base.fractionable
              @x0
              @x1
              (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3))))
           ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(49,12-49,23)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 @x0)
               ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(49,12-49,23)
               (implies
                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(49,12-49,23)
                (Valid
                 ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(49,12-49,23)
                 (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(49,12-49,23)
                (Valid
                 ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(49,12-49,23)
                 (Pulse.C.Types.Base.fractionable @x0 @x1 @x7)))
               ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Base.fsti(49,11-49,92)
               (=
                (Pulse.C.Types.Base.mk_fraction
                 @x0
                 @x1
                 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x3)
                 @x4)
                @x7))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.Base.fsti(49,77-49,86)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.C.Types.Base.fsti(25,4-26,15); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                  (implies
                   ;; def=Pulse.C.Types.Base.fsti(25,5-25,33); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                   (and
                    ;; def=Pulse.C.Types.Base.fsti(25,6-25,17); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                    (Valid
                     ;; def=Pulse.C.Types.Base.fsti(25,6-25,17); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                     (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
                    ;; def=Pulse.C.Types.Base.fsti(25,21-25,32); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                    (Valid
                     ;; def=Pulse.C.Types.Base.fsti(25,21-25,32); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                     (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0))))
                   ;; def=Pulse.C.Types.Base.fsti(26,4-26,14); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                   (Valid
                    ;; def=Pulse.C.Types.Base.fsti(26,4-26,14); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                    (FStar.Real.op_Less_Equals_Dot @x8 (BoxReal 1.0))))
                  ;; def=Pulse.C.Types.Base.fsti(27,4-27,42); use=Pulse.C.Types.Base.fsti(49,77-49,86)
                  (= @x8 (FStar.Real.op_Star_Dot @x3 @x4))
                  ;; def=Pulse.C.Types.Base.fsti(38,52-49,91); use=Pulse.C.Types.Base.fsti(49,11-49,92)
                  (= (Pulse.C.Types.Base.prod_perm @x3 @x4) @x8))
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,55-49,66)
                 (or
                  label_3
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,55-49,66)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(49,55-49,66)
                   (Pulse.C.Types.Base.fractionable @x0 @x1 @x2))))
                :qid @query.3)))
             :qid @query.2))))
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

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_compose, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (p: PulseCore.FractionalPermission.perm)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (ghost_result: t).
;     Pulse.C.Types.Base.fractionable td ghost_result ==>
;     Pulse.C.Types.Base.unknown td == ghost_result ==>
;     Pulse.C.Types.Base.fractionable td (Pulse.C.Types.Base.unknown td)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_unknown’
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
   ;; def=Pulse.C.Types.Base.fsti(70,0-71,57); use=Pulse.C.Types.Base.fsti(70,0-71,57)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(71,28-71,35)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x0)
          ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(71,28-71,35)
          (Valid
           ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.Base.fsti(71,28-71,35)
           (Pulse.C.Types.Base.fractionable @x0 @x1 @x4))
          ;; def=Pulse.C.Types.Base.fsti(38,45-71,39); use=Pulse.C.Types.Base.fsti(71,11-71,56)
          (= (Pulse.C.Types.Base.unknown @x0 @x1) @x4))
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(71,12-71,23)
         (or
          label_1
          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(71,12-71,23)
          (Valid
           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(71,12-71,23)
           (Pulse.C.Types.Base.fractionable @x0 @x1 (Pulse.C.Types.Base.unknown @x0 @x1)))))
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

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_unknown, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.null (Term Term) Term)
(declare-fun Pulse.C.Types.Base.null_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ptr (Term Term) Term)
(declare-fun Pulse.C.Types.Base.ptr_gen (Universe Term) Term)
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(122,2-124,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(122,2-124,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Pulse.C.Types.Base.fsti(122,2-124,17)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Pulse.C.Types.Base.fsti(122,2-124,17)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.C.Types.Base.fsti(122,5-122,16); use=Pulse.C.Types.Base.fsti(122,2-124,17)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; haseq for Tm_refine_1aab04500100aa1ec00f35969cbe3fa5
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(122,2-124,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (p: Pulse.C.Types.Base.ptr td)
;   (v: FStar.Ghost.erased t).
;   (* - Could not prove post-condition *)
;   forall (any_result: b: Prims.bool{b <==> p == Pulse.C.Types.Base.null td})
;     (k: Prims.pure_post Pulse.Lib.Core.slprop).
;     (forall (x: Pulse.Lib.Core.slprop). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(any_result = true) ==>
;     (forall (b: Prims.bool). any_result == b ==> ~(p == Pulse.C.Types.Base.null td))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_or_null’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased U_zero @x0)))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(122,2-124,17)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x0 @x1))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (Prims.pure_post (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
             ;; def=Prims.fst(368,29-368,90); use=Pulse.C.Types.Base.fsti(122,2-124,17)
             (forall ((@x6 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Base.fsti(122,2-124,17)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Base.fsti(122,2-124,17)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.3))
             ;; def=Prims.fst(355,19-355,21); use=Pulse.C.Types.Base.fsti(122,2-124,17)
             (not
              ;; def=Pulse.C.Types.Base.fsti(122,5-122,16); use=Pulse.C.Types.Base.fsti(122,5-122,16)
              (= @x4 (BoxBool true))))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.C.Types.Base.fsti(122,2-124,17)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.bool)
                ;; def=Pulse.C.Types.Base.fsti(122,5-124,17); use=Pulse.C.Types.Base.fsti(122,5-124,17)
                (= @x4 @x6))
               ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(124,14-124,15)
               (or
                label_1
                ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(124,14-124,15)
                (not
                 ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(124,14-124,15)
                 (= @x2 (Pulse.C.Types.Base.null @x0 @x1)))))
              :qid @query.4)))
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

; QUERY ID: (Pulse.C.Types.Base.pts_to_or_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.t2b (Term) Term)
(declare-fun Pulse.C.Types.Base.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.ref (Term Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_f507d7736cb5cac1eb16032a71f8287a (Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.C.Types.Base.ref
;;; Fact-ids: Name Pulse.C.Types.Base.ref; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-116,7); use=Pulse.C.Types.Base.fsti(116,4-116,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.C.Types.Base.ref @x0 @x1) (Tm_refine_f507d7736cb5cac1eb16032a71f8287a @x0 @x1))
    :pattern ((Pulse.C.Types.Base.ref @x0 @x1))
    :qid equation_Pulse.C.Types.Base.ref))
  :named equation_Pulse.C.Types.Base.ref))
; haseq for Tm_refine_0a072959e7be7be61159772bf968ea07
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))))
    :qid haseqTm_refine_0a072959e7be7be61159772bf968ea07))
  :named haseqTm_refine_0a072959e7be7be61159772bf968ea07))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; refinement_interpretation
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,47-636,55)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,47-636,48)
       (BoxBool_proj_0 @x1)
       ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
       (Valid
        ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2)))
    :qid refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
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
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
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
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,16-636,19); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (Prims.t2b @x0) (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
    :pattern ((Prims.t2b @x0))
    :qid typing_Prims.t2b))
  :named typing_Prims.t2b))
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
(declare-fun Tm_refine_75c70690d8c9dafaea798b0ef433f3ef (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-149,7); use=Pulse.C.Types.Base.fsti(144,16-149,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75c70690d8c9dafaea798b0ef433f3ef))
  :named refinement_kinding_Tm_refine_75c70690d8c9dafaea798b0ef433f3ef))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-149,7); use=Pulse.C.Types.Base.fsti(144,16-149,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(111,4-149,7); use=Pulse.C.Types.Base.fsti(144,16-149,15)
      (= @x2 (Pulse.C.Types.Base.null @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_75c70690d8c9dafaea798b0ef433f3ef))
  :named refinement_interpretation_Tm_refine_75c70690d8c9dafaea798b0ef433f3ef))
; haseq for Tm_refine_75c70690d8c9dafaea798b0ef433f3ef
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-149,7); use=Pulse.C.Types.Base.fsti(144,16-149,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x0 @x1 @x2))))
    :qid haseqTm_refine_75c70690d8c9dafaea798b0ef433f3ef))
  :named haseqTm_refine_75c70690d8c9dafaea798b0ef433f3ef))
(declare-fun Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,16-636,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,16-636,19)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,16-636,19)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.C.Types.Base.fsti(122,5-122,16); use=Prims.fst(636,16-636,19)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; haseq for Tm_refine_1aab04500100aa1ec00f35969cbe3fa5
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (p: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (p == Pulse.C.Types.Base.null td)).
;   (forall (_: b: Prims.bool{b <==> p == Pulse.C.Types.Base.null td}).
;       Prims.op_Negation (Prims.t2b (p == Pulse.C.Types.Base.null td) = true) /\
;       Prims.t2b (p == Pulse.C.Types.Base.null td) == _ ==>
;       ~(p == Pulse.C.Types.Base.null td)) /\
;   (match Prims.t2b (p == Pulse.C.Types.Base.null td) with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to p v) ==
;   Pulse.Lib.Core.emp
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.assert_null] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x4 (Tm_refine_75c70690d8c9dafaea798b0ef433f3ef @x3 @x0 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-152,37); use=Pulse.C.Types.Base.fsti(122,2-152,37)
      (and
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x3 @x0 @x1))
           (not
            (BoxBool_proj_0
             (Prims.op_Equality
              Prims.bool
              (Prims.t2b
               (Prims.eq2
                U_zero
                (Pulse.C.Types.Base.ptr @x0 @x1)
                @x3
                (Pulse.C.Types.Base.null @x0 @x1)))
              (BoxBool true))))
           ;; def=Pulse.C.Types.Base.fsti(122,5-122,16); use=Pulse.C.Types.Base.fsti(122,5-122,16)
           (=
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              @x3
              (Pulse.C.Types.Base.null @x0 @x1)))
            @x5))
          ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
          (or
           label_1
           ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
           (not
            ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
            (= @x3 (Pulse.C.Types.Base.null @x0 @x1)))))
         :qid @query.1))
       ;; def=Pulse.C.Types.Base.fsti(122,2-152,37); use=Pulse.C.Types.Base.fsti(122,2-152,37)
       (or
        label_2
        ;; def=Pulse.C.Types.Base.fsti(122,2-152,37); use=Pulse.C.Types.Base.fsti(122,2-152,37)
        (=
         (let
           ((@lb5
             (Prims.t2b
              (Prims.eq2
               U_zero
               (Pulse.C.Types.Base.ptr @x0 @x1)
               @x3
               (Pulse.C.Types.Base.null @x0 @x1)))))
          (ite
           (= @lb5 (BoxBool true))
           (Pulse.Lib.Core.emp Dummy_value)
           (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2)))
         (Pulse.Lib.Core.emp Dummy_value)))))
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

; QUERY ID: (Pulse.C.Types.Base.assert_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4f361bfc7f764b30635a76dadbd4e786 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(167,18-167,35); use=Pulse.C.Types.Base.fsti(167,18-167,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(167,18-167,35); use=Pulse.C.Types.Base.fsti(167,18-167,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(167,18-167,35); use=Pulse.C.Types.Base.fsti(167,18-167,35)
      (not
       ;; def=Pulse.C.Types.Base.fsti(167,24-167,26); use=Pulse.C.Types.Base.fsti(167,24-167,26)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; haseq for Tm_refine_4f361bfc7f764b30635a76dadbd4e786
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(167,18-167,35); use=Pulse.C.Types.Base.fsti(167,18-167,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2))))
    :qid haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (p: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (~(p == Pulse.C.Types.Base.null td))).
;   ~(p == Pulse.C.Types.Base.null td)
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(169,5-169,11): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Base.fsti(171,2-171,46): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.assert_not_null] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x4 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x3 @x0 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
       (not
        ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
        (= @x3 (Pulse.C.Types.Base.null @x0 @x1)))))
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

; QUERY ID: (Pulse.C.Types.Base.assert_not_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4f361bfc7f764b30635a76dadbd4e786 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
      (not
       ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; haseq for Tm_refine_4f361bfc7f764b30635a76dadbd4e786
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2))))
    :qid haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (p: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (~(p == Pulse.C.Types.Base.null td))).
;   ~(p == Pulse.C.Types.Base.null td)
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(171,35-171,41): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Base.fsti(171,2-171,46): check_rewrite
; @Pulse.C.Types.Base.fsti(171,2-171,46): Tm_Rewrite
; @Pulse.C.Types.Base.fsti(171,2-171,46): check_bind
; @Pulse.C.Types.Base.fsti(171,2-171,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(171,2-171,46): check_assert
; @Pulse.C.Types.Base.fsti(171,2-171,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(171,2-171,46): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.assert_not_null] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x4 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x3 @x0 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
       (not
        ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
        (= @x3 (Pulse.C.Types.Base.null @x0 @x1)))))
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

; QUERY ID: (Pulse.C.Types.Base.assert_not_null, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4f361bfc7f764b30635a76dadbd4e786 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_kinding_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
      (not
       ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named refinement_interpretation_Tm_refine_4f361bfc7f764b30635a76dadbd4e786))
; haseq for Tm_refine_4f361bfc7f764b30635a76dadbd4e786
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(111,4-165,10); use=Pulse.C.Types.Base.fsti(160,16-165,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x0 @x1 @x2))))
    :qid haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
  :named haseqTm_refine_4f361bfc7f764b30635a76dadbd4e786))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (p: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (~(p == Pulse.C.Types.Base.null td))).
;   (match Prims.t2b (p == Pulse.C.Types.Base.null td) with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to p v) ==
;   Pulse.C.Types.Base.pts_to p v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.assert_not_null] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x4 (Tm_refine_4f361bfc7f764b30635a76dadbd4e786 @x3 @x0 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-171,41); use=Pulse.C.Types.Base.fsti(122,2-171,41)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(122,2-171,41); use=Pulse.C.Types.Base.fsti(122,2-171,41)
       (=
        (let
          ((@lb5
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              @x3
              (Pulse.C.Types.Base.null @x0 @x1)))))
         (ite
          (= @lb5 (BoxBool true))
          (Pulse.Lib.Core.emp Dummy_value)
          (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2)))
        (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2))))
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

; QUERY ID: (Pulse.C.Types.Base.assert_not_null, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.ref td).
;   Pulse.C.Types.Base.pts_to x v ==
;   (match Prims.t2b (x == Pulse.C.Types.Base.null td) with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to x v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.void_ptr_of_ref] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-195,17); use=Pulse.C.Types.Base.fsti(122,2-195,17)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(122,2-195,17); use=Pulse.C.Types.Base.fsti(122,2-195,17)
       (=
        (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2)
        (let
          ((@lb4
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              @x3
              (Pulse.C.Types.Base.null @x0 @x1)))))
         (ite
          (= @lb4 (BoxBool true))
          (Pulse.Lib.Core.emp Dummy_value)
          (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2))))))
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

; QUERY ID: (Pulse.C.Types.Base.void_ptr_of_ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.void_ptr () Term)
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Base.void_ptr; Namespace Pulse.C.Types.Base
(assert
 (! (HasType Pulse.C.Types.Base.void_ptr (Tm_type U_zero))
  :named function_token_typing_Pulse.C.Types.Base.void_ptr))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,4-93,29); use=Pulse.C.Types.Base.fsti(93,4-93,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.C.Types.Base.ptr_gen @u0 @x1)))
     (HasType (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen @u0 @x1 @x2) Pulse.C.Types.Base.void_ptr))
    :pattern ((Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen))
  :named typing_Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.void_ptr; Namespace Pulse.C.Types.Base
(assert
 (! (HasType Pulse.C.Types.Base.void_ptr (Tm_type U_zero)) :named typing_Pulse.C.Types.Base.void_ptr))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_96cb754d6d71dd4745184682c519768c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
      (= @x2 (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
; haseq for Tm_refine_96cb754d6d71dd4745184682c519768c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2))))
    :qid haseqTm_refine_96cb754d6d71dd4745184682c519768c))
  :named haseqTm_refine_96cb754d6d71dd4745184682c519768c))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.ref td)
;   (__: Prims.unit)
;   (res: Pulse.C.Types.Base.void_ptr)
;   (__: Prims.squash (res == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x)).
;   (match Prims.t2b (x == Pulse.C.Types.Base.null td) with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to x v) ==
;   Pulse.C.Types.Base.pts_to x v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.void_ptr_of_ref] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.C.Types.Base.void_ptr)
       (HasType @x6 (Tm_refine_96cb754d6d71dd4745184682c519768c @x5 @x0 @x3)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-197,41); use=Pulse.C.Types.Base.fsti(122,2-197,41)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(122,2-197,41); use=Pulse.C.Types.Base.fsti(122,2-197,41)
       (=
        (let
          ((@lb7
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              @x3
              (Pulse.C.Types.Base.null @x0 @x1)))))
         (ite
          (= @lb7 (BoxBool true))
          (Pulse.Lib.Core.emp Dummy_value)
          (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2)))
        (Pulse.C.Types.Base.pts_to @x0 @x1 @x3 @x2))))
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

; QUERY ID: (Pulse.C.Types.Base.void_ptr_of_ref, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_96cb754d6d71dd4745184682c519768c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
      (= @x2 (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
; haseq for Tm_refine_96cb754d6d71dd4745184682c519768c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2))))
    :qid haseqTm_refine_96cb754d6d71dd4745184682c519768c))
  :named haseqTm_refine_96cb754d6d71dd4745184682c519768c))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.ref td)
;   (__: Prims.unit)
;   (res: Pulse.C.Types.Base.void_ptr)
;   (__: Prims.squash (res == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x))
;   (__: Prims.unit).
;   res == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(198,2-198,5): check_return
; @Pulse.C.Types.Base.fsti(198,2-198,5): Tm_Return
; @Pulse.C.Types.Base.fsti(197,2-197,46): check_bind
; @Pulse.C.Types.Base.fsti(197,2-197,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(197,2-197,46): check_assert
; @Pulse.C.Types.Base.fsti(197,2-197,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(195,47-198,5): check_bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): Tm_Bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): check_tot_bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): Tm_TotBind
; @Pulse.C.Types.Base.fsti(195,2-195,46): check_bind
; @Pulse.C.Types.Base.fsti(195,2-195,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(195,2-195,46): check_assert
; @Pulse.C.Types.Base.fsti(195,2-195,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(195,2-198,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.void_ptr_of_ref] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.C.Types.Base.void_ptr)
       (HasType @x6 (Tm_refine_96cb754d6d71dd4745184682c519768c @x5 @x0 @x3))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.C.Types.Base.fsti(81,0-192,36); use=Pulse.C.Types.Base.fsti(186,44-192,36)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(81,0-192,36); use=Pulse.C.Types.Base.fsti(186,44-192,36)
       (= @x5 (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen U_zero @x0 @x3))))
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

; QUERY ID: (Pulse.C.Types.Base.void_ptr_of_ref, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_96cb754d6d71dd4745184682c519768c (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_kinding_Tm_refine_96cb754d6d71dd4745184682c519768c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
      (= @x2 (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_96cb754d6d71dd4745184682c519768c @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
  :named refinement_interpretation_Tm_refine_96cb754d6d71dd4745184682c519768c))
; haseq for Tm_refine_96cb754d6d71dd4745184682c519768c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(93,0-196,29); use=Pulse.C.Types.Base.fsti(180,4-196,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_96cb754d6d71dd4745184682c519768c @x0 @x1 @x2))))
    :qid haseqTm_refine_96cb754d6d71dd4745184682c519768c))
  :named haseqTm_refine_96cb754d6d71dd4745184682c519768c))

; Encoding query formula : forall (t: Type0) (td: Pulse.C.Types.Base.typedef t) (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.ref td) (__: Prims.unit) (res: Pulse.C.Types.Base.void_ptr)
;   (__: Prims.squash (res == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x)) (__: Prims.unit)
;   (__: Pulse.C.Types.Base.void_ptr)
;   (__: Prims.squash (__ == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x)).
;   __ == Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen x
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(198,2-198,5): check_return
; @Pulse.C.Types.Base.fsti(198,2-198,5): Tm_Return
; @Pulse.C.Types.Base.fsti(197,2-197,46): check_bind
; @Pulse.C.Types.Base.fsti(197,2-197,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(197,2-197,46): check_assert
; @Pulse.C.Types.Base.fsti(197,2-197,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(195,47-198,5): check_bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): Tm_Bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): check_tot_bind
; @Pulse.C.Types.Base.fsti(195,47-198,5): Tm_TotBind
; @Pulse.C.Types.Base.fsti(195,2-195,46): check_bind
; @Pulse.C.Types.Base.fsti(195,2-195,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(195,2-195,46): check_assert
; @Pulse.C.Types.Base.fsti(195,2-195,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(195,2-198,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.void_ptr_of_ref] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x4 Prims.unit)
       (HasType @x5 Pulse.C.Types.Base.void_ptr)
       (HasType @x6 (Tm_refine_96cb754d6d71dd4745184682c519768c @x5 @x0 @x3))
       (HasType @x7 Prims.unit)
       (HasType @x8 Pulse.C.Types.Base.void_ptr)
       (HasType @x9 (Tm_refine_96cb754d6d71dd4745184682c519768c @x8 @x0 @x3)))
      ;; def=Pulse.C.Types.Base.fsti(81,0-192,36); use=Pulse.C.Types.Base.fsti(186,44-192,36)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(81,0-192,36); use=Pulse.C.Types.Base.fsti(186,44-192,36)
       (= @x8 (Pulse.C.Types.Base.ghost_void_ptr_of_ptr_gen U_zero @x0 @x3))))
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

; QUERY ID: (Pulse.C.Types.Base.void_ptr_of_ref, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr (Universe Term Term) Term)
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
; free var typing
;;; Fact-ids: Name Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr; Namespace Pulse.C.Types.Base
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(94,4-94,29); use=Pulse.C.Types.Base.fsti(94,4-94,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Pulse.C.Types.Base.void_ptr) (HasType @x2 (Tm_type @u0)))
     (HasType
      (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr @u0 @x1 @x2)
      (Pulse.C.Types.Base.ptr_gen @u0 @x2)))
    :pattern ((Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr))
  :named typing_Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
      (=
       (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x2 @x3)
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; haseq for Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.void_ptr)
;   (y': FStar.Ghost.erased (Pulse.C.Types.Base.ref td))
;   (__: Prims.squash (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == y')).
;   Pulse.C.Types.Base.pts_to y' v ==
;   (match
;       Prims.t2b (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == Pulse.C.Types.Base.null td)
;     with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t) v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.ref_of_void_ptr] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 Pulse.C.Types.Base.void_ptr)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Base.ref @x0 @x1)))
       (HasType @x5 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x3 @x0 @x1 @x4)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-224,17); use=Pulse.C.Types.Base.fsti(122,2-224,17)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(122,2-224,17); use=Pulse.C.Types.Base.fsti(122,2-224,17)
       (=
        (Pulse.C.Types.Base.pts_to
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x0 @x1) @x4)
         @x2)
        (let
          ((@lb6
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x0)
              (Pulse.C.Types.Base.null @x0 @x1)))))
         (ite
          (= @lb6 (BoxBool true))
          (Pulse.Lib.Core.emp Dummy_value)
          (Pulse.C.Types.Base.pts_to
           @x0
           @x1
           (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x0)
           @x2))))))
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

; QUERY ID: (Pulse.C.Types.Base.ref_of_void_ptr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
      (=
       (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x2 @x3)
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; haseq for Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
(declare-fun Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
      (= @x2 (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; haseq for Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2))))
    :qid haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.void_ptr)
;   (y': FStar.Ghost.erased (Pulse.C.Types.Base.ref td))
;   (__: Prims.squash (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == y'))
;   (__: Prims.unit)
;   (y: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (y == Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t)).
;   ~(y == Pulse.C.Types.Base.null td)
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(226,35-226,41): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_rewrite
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_Rewrite
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_assert
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_tot_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_TotBind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_assert
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,2-227,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.ref_of_void_ptr] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 Pulse.C.Types.Base.void_ptr)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Base.ref @x0 @x1)))
       (HasType @x5 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x3 @x0 @x1 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x8 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x7 @x3 @x0)))
      ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(116,62-116,78)
       (not
        ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(116,64-116,78)
        (= @x7 (Pulse.C.Types.Base.null @x0 @x1)))))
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

; QUERY ID: (Pulse.C.Types.Base.ref_of_void_ptr, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
      (=
       (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x2 @x3)
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; haseq for Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
(declare-fun Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
      (= @x2 (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; haseq for Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2))))
    :qid haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.void_ptr)
;   (y': FStar.Ghost.erased (Pulse.C.Types.Base.ref td))
;   (__: Prims.squash (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == y'))
;   (__: Prims.unit)
;   (y: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (y == Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t)).
;   (match Prims.t2b (y == Pulse.C.Types.Base.null td) with
;     | true -> Pulse.Lib.Core.emp
;     | _ -> Pulse.C.Types.Base.pts_to y v) ==
;   Pulse.C.Types.Base.pts_to y v
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.ref_of_void_ptr] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 Pulse.C.Types.Base.void_ptr)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Base.ref @x0 @x1)))
       (HasType @x5 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x3 @x0 @x1 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x8 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x7 @x3 @x0)))
      ;; def=Pulse.C.Types.Base.fsti(122,2-226,41); use=Pulse.C.Types.Base.fsti(122,2-226,41)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(122,2-226,41); use=Pulse.C.Types.Base.fsti(122,2-226,41)
       (=
        (let
          ((@lb9
            (Prims.t2b
             (Prims.eq2
              U_zero
              (Pulse.C.Types.Base.ptr @x0 @x1)
              @x7
              (Pulse.C.Types.Base.null @x0 @x1)))))
         (ite
          (= @lb9 (BoxBool true))
          (Pulse.Lib.Core.emp Dummy_value)
          (Pulse.C.Types.Base.pts_to @x0 @x1 @x7 @x2)))
        (Pulse.C.Types.Base.pts_to @x0 @x1 @x7 @x2))))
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

; QUERY ID: (Pulse.C.Types.Base.ref_of_void_ptr, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
      (=
       (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x2 @x3)
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; haseq for Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
(declare-fun Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
      (= @x2 (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; haseq for Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2))))
    :qid haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; Encoding query formula : forall (t: Type0) (td: Pulse.C.Types.Base.typedef t) (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.void_ptr) (y': FStar.Ghost.erased (Pulse.C.Types.Base.ref td))
;   (__: Prims.squash (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == y')) (__: Prims.unit)
;   (y: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (y == Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t)) (__: Prims.unit).
;   y' == y
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(227,2-227,3): check_return
; @Pulse.C.Types.Base.fsti(227,2-227,3): Tm_Return
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_assert
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_tot_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_TotBind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_assert
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,2-227,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.ref_of_void_ptr] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 Pulse.C.Types.Base.void_ptr)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Base.ref @x0 @x1)))
       (HasType @x5 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x3 @x0 @x1 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x8 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x7 @x3 @x0))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
       (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x0 @x1) @x4) @x7)))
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

; QUERY ID: (Pulse.C.Types.Base.ref_of_void_ptr, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_kinding_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
      (=
       (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x2 @x3)
       (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named refinement_interpretation_Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
; haseq for Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-216,52); use=Pulse.C.Types.Base.fsti(94,74-216,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
  :named haseqTm_refine_2ff701d397e745e94ac5b1a3ba2e7b43))
(declare-fun Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_kinding_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
      (= @x2 (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr U_zero @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named refinement_interpretation_Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
; haseq for Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(89,0-225,37); use=Pulse.C.Types.Base.fsti(111,49-225,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x0 @x1 @x2))))
    :qid haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
  :named haseqTm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8))
(declare-fun Tm_refine_cf0f61f3e100f75c0ea44685d306a178 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf0f61f3e100f75c0ea44685d306a178))
  :named refinement_kinding_Tm_refine_cf0f61f3e100f75c0ea44685d306a178))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
      (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_cf0f61f3e100f75c0ea44685d306a178))
  :named refinement_interpretation_Tm_refine_cf0f61f3e100f75c0ea44685d306a178))
; haseq for Tm_refine_cf0f61f3e100f75c0ea44685d306a178
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_cf0f61f3e100f75c0ea44685d306a178))
  :named haseqTm_refine_cf0f61f3e100f75c0ea44685d306a178))
; Encoding query formula : forall (t: Type0) (td: Pulse.C.Types.Base.typedef t) (v: FStar.Ghost.erased t)
;   (x: Pulse.C.Types.Base.void_ptr) (y': FStar.Ghost.erased (Pulse.C.Types.Base.ref td))
;   (__: Prims.squash (Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t == y')) (__: Prims.unit)
;   (y: Pulse.C.Types.Base.ptr td)
;   (__: Prims.squash (y == Pulse.C.Types.Base.ghost_ptr_gen_of_void_ptr x t)) (__: Prims.unit)
;   (__: Pulse.C.Types.Base.ref td) (__: Prims.squash (y' == __)).
;   y' == __
; Context: While encoding a query
; @Pulse.C.Types.Base.fsti(227,2-227,3): check_return
; @Pulse.C.Types.Base.fsti(227,2-227,3): Tm_Return
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_Bind
; @Pulse.C.Types.Base.fsti(226,2-226,46): check_assert
; @Pulse.C.Types.Base.fsti(226,2-226,46): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): check_tot_bind
; @Pulse.C.Types.Base.fsti(224,85-227,3): Tm_TotBind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_Bind
; @Pulse.C.Types.Base.fsti(224,2-224,84): check_assert
; @Pulse.C.Types.Base.fsti(224,2-224,84): Tm_ProofHintWithBinders
; @Pulse.C.Types.Base.fsti(224,2-227,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.Base.ref_of_void_ptr] (...)’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 Pulse.C.Types.Base.void_ptr)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.C.Types.Base.ref @x0 @x1)))
       (HasType @x5 (Tm_refine_2ff701d397e745e94ac5b1a3ba2e7b43 @x3 @x0 @x1 @x4))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Pulse.C.Types.Base.ptr @x0 @x1))
       (HasType @x8 (Tm_refine_7484c7c9f5a43da83f6d1bcc9c41b8e8 @x7 @x3 @x0))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x11 (Tm_refine_cf0f61f3e100f75c0ea44685d306a178 @x0 @x1 @x4 @x10)))
      ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
      (or
       label_1
       ;; def=Pulse.C.Types.Base.fsti(116,4-221,24); use=Pulse.C.Types.Base.fsti(213,44-221,24)
       (= (FStar.Ghost.reveal U_zero (Pulse.C.Types.Base.ref @x0 @x1) @x4) @x10)))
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

; QUERY ID: (Pulse.C.Types.Base.ref_of_void_ptr, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(273,2-275,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_kinding_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(273,2-275,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Pulse.C.Types.Base.fsti(273,2-275,17)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Pulse.C.Types.Base.fsti(273,2-275,17)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.C.Types.Base.fsti(273,5-273,16); use=Pulse.C.Types.Base.fsti(273,2-275,17)
       (= @x2 (Pulse.C.Types.Base.null @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named refinement_interpretation_Tm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; haseq for Tm_refine_1aab04500100aa1ec00f35969cbe3fa5
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.C.Types.Base.fsti(273,2-275,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
  :named haseqTm_refine_1aab04500100aa1ec00f35969cbe3fa5))
; Encoding query formula : forall (t: Type0) (td: Pulse.C.Types.Base.typedef t) (r: Pulse.C.Types.Base.ptr td).
;   (* - Could not prove post-condition *)
;   forall (any_result: b: Prims.bool{b <==> r == Pulse.C.Types.Base.null td})
;     (k: Prims.pure_post Pulse.Lib.Core.slprop).
;     (forall (x: Pulse.Lib.Core.slprop). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(any_result = true) ==>
;     (forall (b: Prims.bool). any_result == b ==> ~(r == Pulse.C.Types.Base.null td))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let freeable_or_null’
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
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Pulse.C.Types.Base.ptr @x0 @x1)))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(273,2-275,17)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_1aab04500100aa1ec00f35969cbe3fa5 @x2 @x0 @x1))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (Prims.pure_post (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
             ;; def=Prims.fst(368,29-368,90); use=Pulse.C.Types.Base.fsti(273,2-275,17)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Base.fsti(273,2-275,17)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.Base.fsti(273,2-275,17)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3))
             ;; def=Prims.fst(355,19-355,21); use=Pulse.C.Types.Base.fsti(273,2-275,17)
             (not
              ;; def=Pulse.C.Types.Base.fsti(273,5-273,16); use=Pulse.C.Types.Base.fsti(273,5-273,16)
              (= @x3 (BoxBool true))))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.C.Types.Base.fsti(273,2-275,17)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.bool)
                ;; def=Pulse.C.Types.Base.fsti(273,5-275,17); use=Pulse.C.Types.Base.fsti(273,5-275,17)
                (= @x3 @x5))
               ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(275,16-275,17)
               (or
                label_1
                ;; def=Pulse.C.Types.Base.fsti(116,62-116,78); use=Pulse.C.Types.Base.fsti(275,16-275,17)
                (not
                 ;; def=Pulse.C.Types.Base.fsti(116,64-116,78); use=Pulse.C.Types.Base.fsti(275,16-275,17)
                 (= @x2 (Pulse.C.Types.Base.null @x0 @x1)))))
              :qid @query.4)))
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

; QUERY ID: (Pulse.C.Types.Base.freeable_or_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: Pulse.Lib.Core.timeless_pure
;;; Fact-ids: Name Pulse.Lib.Core.timeless_pure; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_pure))
  :named lemma_Pulse.Lib.Core.timeless_pure))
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
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(81,4-81,8); use=Pulse.Lib.Core.fsti(81,4-81,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (r: Pulse.C.Types.Base.ref td)
;   (v: t{Pulse.C.Types.Base.fractionable td v})
;   (p: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm).
;   Pulse.C.Types.Base.fractionable td v /\
;   (forall (ghost_result: t).
;       (p <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction td v p == ghost_result ==>
;       (forall (any_result: FStar.Ghost.erased t).
;           Pulse.C.Types.Base.mk_fraction td v p == any_result ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p) == any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p) **
;                   Pulse.Lib.Core.pure (p == p1 +. p2 /\ p <=. 1.0R) ==
;                   any_result ==>
;                   (forall (_: Prims.unit).
;                       (* - Could not prove post-condition *)
;                       Pulse.C.Types.Base.fractionable td v /\
;                       (forall (ghost_result: t).
;                           (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;                           Pulse.C.Types.Base.mk_fraction td v p1 == ghost_result ==>
;                           (forall (any_result: FStar.Ghost.erased t).
;                               Pulse.C.Types.Base.mk_fraction td v p1 == any_result ==>
;                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                   Pulse.C.Types.Base.pts_to r
;                                     (Pulse.C.Types.Base.mk_fraction td v p1) ==
;                                   any_result ==>
;                                   Pulse.C.Types.Base.fractionable td v))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_split_gen’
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
   ;; def=Pulse.C.Types.Base.fsti(311,0-317,77); use=Pulse.C.Types.Base.fsti(311,0-317,77)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x3 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(314,13-314,24)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(314,13-314,24)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(314,13-314,24)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(314,13-314,24)
         (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(314,13-314,24)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(314,13-314,24)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(314,13-314,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(314,13-314,24)
             (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(314,13-314,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(314,13-314,24)
             (Pulse.C.Types.Base.fractionable @x0 @x1 @x7)))
           ;; def=Pulse.C.Types.Base.fsti(312,7-317,77); use=Pulse.C.Types.Base.fsti(312,7-317,77)
           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4) @x7))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(312,7-317,77)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (FStar.Ghost.erased U_zero @x0))
              ;; def=Pulse.C.Types.Base.fsti(118,61-314,32); use=Pulse.C.Types.Base.fsti(312,7-317,77)
              (= (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)) @x8))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(312,7-317,77)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(312,7-317,77)
                 (=
                  (Pulse.C.Types.Base.pts_to
                   @x0
                   @x1
                   @x2
                   (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)))
                  @x9))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(312,7-317,77)
                (forall ((@x10 Term))
                 (! (implies
                   (and
                    (HasType @x10 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.C.Types.Base.fsti(312,7-317,77)
                    (=
                     (Pulse.Lib.Core.op_Star_Star
                      (Pulse.C.Types.Base.pts_to
                       @x0
                       @x1
                       @x2
                       (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)))
                      (Pulse.Lib.Core.pure
                       (Prims.l_and
                        (Prims.eq2 U_zero FStar.Real.real @x4 (FStar.Real.op_Plus_Dot @x5 @x6))
                        (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))))
                     @x10))
                   ;; def=Pulse.C.Types.Base.fsti(312,7-317,77); use=Pulse.C.Types.Base.fsti(312,7-317,77)
                   (forall ((@x11 Term))
                    (! (implies
                      (HasType @x11 Prims.unit)
                      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                      (and
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                       (or
                        label_2
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                        (Valid
                         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                         (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
                       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 @x0)
                           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                           (implies
                            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                            (Valid
                             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                             (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                            (Valid
                             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(317,22-317,33)
                             (Pulse.C.Types.Base.fractionable @x0 @x1 @x12)))
                           ;; def=Pulse.C.Types.Base.fsti(317,12-317,76); use=Pulse.C.Types.Base.fsti(317,12-317,76)
                           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5) @x12))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(317,12-317,76)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 (FStar.Ghost.erased U_zero @x0))
                              ;; def=Pulse.C.Types.Base.fsti(118,61-317,42); use=Pulse.C.Types.Base.fsti(317,12-317,76)
                              (=
                               (FStar.Ghost.hide
                                U_zero
                                @x0
                                (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5))
                               @x13))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(317,12-317,76)
                             (forall ((@x14 Term))
                              (! (implies
                                (and
                                 (HasType @x14 Pulse.Lib.Core.slprop)
                                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(317,12-317,76)
                                 (=
                                  (Pulse.C.Types.Base.pts_to
                                   @x0
                                   @x1
                                   @x2
                                   (FStar.Ghost.hide
                                    U_zero
                                    @x0
                                    (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)))
                                  @x14))
                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,56-317,67)
                                (or
                                 label_3
                                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,56-317,67)
                                 (Valid
                                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(317,56-317,67)
                                  (Pulse.C.Types.Base.fractionable @x0 @x1 @x3))))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_split_gen, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_503a889771f6d0090ead7d6100086f87 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(320,42-320,83); use=Pulse.C.Types.Base.fsti(320,42-320,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_503a889771f6d0090ead7d6100086f87 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_503a889771f6d0090ead7d6100086f87 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_503a889771f6d0090ead7d6100086f87))
  :named refinement_kinding_Tm_refine_503a889771f6d0090ead7d6100086f87))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(320,42-320,83); use=Pulse.C.Types.Base.fsti(320,42-320,83)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_503a889771f6d0090ead7d6100086f87 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero @x2))
      ;; def=Pulse.C.Types.Base.fsti(320,63-320,80); use=Pulse.C.Types.Base.fsti(320,63-320,80)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(320,63-320,80); use=Pulse.C.Types.Base.fsti(320,63-320,80)
       (Pulse.C.Types.Base.fractionable @x2 @x3 (FStar.Ghost.reveal U_zero @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_503a889771f6d0090ead7d6100086f87 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_503a889771f6d0090ead7d6100086f87))
  :named refinement_interpretation_Tm_refine_503a889771f6d0090ead7d6100086f87))
; haseq for Tm_refine_503a889771f6d0090ead7d6100086f87
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(320,42-320,83); use=Pulse.C.Types.Base.fsti(320,42-320,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_503a889771f6d0090ead7d6100086f87 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_503a889771f6d0090ead7d6100086f87 @x0 @x1))))
    :qid haseqTm_refine_503a889771f6d0090ead7d6100086f87))
  :named haseqTm_refine_503a889771f6d0090ead7d6100086f87))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (r: Pulse.C.Types.Base.ref td)
;   (v: FStar.Ghost.erased t {Pulse.C.Types.Base.fractionable td v})
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (any_result: t).
;     v == any_result ==>
;     Pulse.C.Types.Base.fractionable td v /\
;     (forall (ghost_result: t).
;         (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;         Pulse.C.Types.Base.mk_fraction td v p1 == ghost_result ==>
;         (forall (any_result: FStar.Ghost.erased t).
;             Pulse.C.Types.Base.mk_fraction td v p1 == any_result ==>
;             (forall (any_result: Pulse.Lib.Core.slprop).
;                 Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p1) == any_result ==>
;                 (forall (any_result: t). v == any_result ==> Pulse.C.Types.Base.fractionable td v)))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_split’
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
   ;; def=Pulse.C.Types.Base.fsti(319,0-325,77); use=Pulse.C.Types.Base.fsti(319,0-325,77)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x3 (Tm_refine_503a889771f6d0090ead7d6100086f87 @x0 @x1))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(325,12-325,76)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 @x0)
          ;; def=Pulse.C.Types.Base.fsti(38,45-320,44); use=Pulse.C.Types.Base.fsti(325,12-325,76)
          (= (FStar.Ghost.reveal U_zero @x0 @x3) @x7))
         ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(325,22-325,33)
         (and
          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,22-325,33)
          (or
           label_1
           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,22-325,33)
           (Valid
            ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,22-325,33)
            (Pulse.C.Types.Base.fractionable @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x3))))
          ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(325,22-325,33)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(325,22-325,33)
              (implies
               ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(325,22-325,33)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(325,22-325,33)
                (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
               ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(325,22-325,33)
               (Valid
                ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(325,22-325,33)
                (Pulse.C.Types.Base.fractionable @x0 @x1 @x8)))
              ;; def=Pulse.C.Types.Base.fsti(325,12-325,76); use=Pulse.C.Types.Base.fsti(325,12-325,76)
              (=
               (Pulse.C.Types.Base.mk_fraction @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x3) @x4)
               @x8))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(325,12-325,76)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (FStar.Ghost.erased U_zero @x0))
                 ;; def=Pulse.C.Types.Base.fsti(118,61-325,42); use=Pulse.C.Types.Base.fsti(325,12-325,76)
                 (=
                  (FStar.Ghost.hide
                   U_zero
                   @x0
                   (Pulse.C.Types.Base.mk_fraction @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x3) @x4))
                  @x9))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(325,12-325,76)
                (forall ((@x10 Term))
                 (! (implies
                   (and
                    (HasType @x10 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(325,12-325,76)
                    (=
                     (Pulse.C.Types.Base.pts_to
                      @x0
                      @x1
                      @x2
                      (FStar.Ghost.hide
                       U_zero
                       @x0
                       (Pulse.C.Types.Base.mk_fraction
                        @x0
                        @x1
                        (FStar.Ghost.reveal U_zero @x0 @x3)
                        @x4)))
                     @x10))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(325,12-325,76)
                   (forall ((@x11 Term))
                    (! (implies
                      (and
                       (HasType @x11 @x0)
                       ;; def=Pulse.C.Types.Base.fsti(38,45-320,44); use=Pulse.C.Types.Base.fsti(325,12-325,76)
                       (= (FStar.Ghost.reveal U_zero @x0 @x3) @x11))
                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,56-325,67)
                      (or
                       label_2
                       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,56-325,67)
                       (Valid
                        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(325,56-325,67)
                        (Pulse.C.Types.Base.fractionable @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x3)))))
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

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_split, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (r: Pulse.C.Types.Base.ref td)
;   (v: t{Pulse.C.Types.Base.fractionable td v})
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm).
;   Pulse.C.Types.Base.fractionable td v /\
;   (forall (ghost_result: t).
;       (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction td v p1 == ghost_result ==>
;       (forall (any_result: FStar.Ghost.erased t).
;           Pulse.C.Types.Base.mk_fraction td v p1 == any_result ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p1) == any_result ==>
;               Pulse.C.Types.Base.fractionable td v /\
;               (forall (ghost_result: t).
;                   (p2 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;                   Pulse.C.Types.Base.mk_fraction td v p2 == ghost_result ==>
;                   (forall (any_result: FStar.Ghost.erased t).
;                       Pulse.C.Types.Base.mk_fraction td v p2 == any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p2) ==
;                           any_result ==>
;                           (forall (any_result: Pulse.Lib.Core.slprop).
;                               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p1) **
;                               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v p2) ==
;                               any_result ==>
;                               (forall (_: Prims.unit).
;                                   (* - Could not prove post-condition *)
;                                   p1 +. p2 >. 0.0R /\
;                                   (forall (return_val: PulseCore.FractionalPermission.perm).
;                                       return_val == p1 +. p2 ==>
;                                       Pulse.C.Types.Base.fractionable td v)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.mk_fraction_join’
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
   ;; def=Pulse.C.Types.Base.fsti(332,0-336,51); use=Pulse.C.Types.Base.fsti(332,0-336,51)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x3 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(335,13-335,24)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,13-335,24)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,13-335,24)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,13-335,24)
         (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(335,13-335,24)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(335,13-335,24)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(335,13-335,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(335,13-335,24)
             (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(335,13-335,24)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(335,13-335,24)
             (Pulse.C.Types.Base.fractionable @x0 @x1 @x6)))
           ;; def=Pulse.C.Types.Base.fsti(333,7-336,51); use=Pulse.C.Types.Base.fsti(333,7-336,51)
           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4) @x6))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(333,7-336,51)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (FStar.Ghost.erased U_zero @x0))
              ;; def=Pulse.C.Types.Base.fsti(118,61-335,33); use=Pulse.C.Types.Base.fsti(333,7-336,51)
              (= (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)) @x7))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(333,7-336,51)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                 (=
                  (Pulse.C.Types.Base.pts_to
                   @x0
                   @x1
                   @x2
                   (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)))
                  @x8))
                ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                (and
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                 (or
                  label_2
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                   (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
                 ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 @x0)
                     ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                     (implies
                      ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                       (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                      ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(335,47-335,58)
                       (Pulse.C.Types.Base.fractionable @x0 @x1 @x9)))
                     ;; def=Pulse.C.Types.Base.fsti(333,7-336,51); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                     (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5) @x9))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (FStar.Ghost.erased U_zero @x0))
                        ;; def=Pulse.C.Types.Base.fsti(118,61-335,67); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                        (=
                         (FStar.Ghost.hide
                          U_zero
                          @x0
                          (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5))
                         @x10))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType @x11 Pulse.Lib.Core.slprop)
                           ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                           (=
                            (Pulse.C.Types.Base.pts_to
                             @x0
                             @x1
                             @x2
                             (FStar.Ghost.hide
                              U_zero
                              @x0
                              (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)))
                            @x11))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 Pulse.Lib.Core.slprop)
                              ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                              (=
                               (Pulse.Lib.Core.op_Star_Star
                                (Pulse.C.Types.Base.pts_to
                                 @x0
                                 @x1
                                 @x2
                                 (FStar.Ghost.hide
                                  U_zero
                                  @x0
                                  (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x4)))
                                (Pulse.C.Types.Base.pts_to
                                 @x0
                                 @x1
                                 @x2
                                 (FStar.Ghost.hide
                                  U_zero
                                  @x0
                                  (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5))))
                               @x12))
                             ;; def=Pulse.C.Types.Base.fsti(333,7-336,51); use=Pulse.C.Types.Base.fsti(333,7-336,51)
                             (forall ((@x13 Term))
                              (! (implies
                                (HasType @x13 Prims.unit)
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Base.fsti(336,12-336,50)
                                (and
                                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.C.Types.Base.fsti(336,39-336,49)
                                 (or
                                  label_3
                                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.C.Types.Base.fsti(336,39-336,49)
                                  (Valid
                                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.C.Types.Base.fsti(336,39-336,49)
                                   (FStar.Real.op_Greater_Dot
                                    (FStar.Real.op_Plus_Dot @x4 @x5)
                                    (BoxReal 0.0))))
                                 ;; def=Prims.fst(322,2-322,58); use=Pulse.C.Types.Base.fsti(336,12-336,50)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 PulseCore.FractionalPermission.perm)
                                     ;; def=Prims.fst(322,26-322,41); use=Pulse.C.Types.Base.fsti(336,12-336,50)
                                     (= @x14 (FStar.Real.op_Plus_Dot @x4 @x5)))
                                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(336,22-336,33)
                                    (or
                                     label_4
                                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(336,22-336,33)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(336,22-336,33)
                                      (Pulse.C.Types.Base.fractionable @x0 @x1 @x3))))
                                   :qid @query.9))))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Base.mk_fraction_join, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.Base.full (Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v1: t{Pulse.C.Types.Base.fractionable td v1})
;   (v2: t{Pulse.C.Types.Base.fractionable td v2})
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm)
;   (r: Pulse.C.Types.Base.ref td).
;   Pulse.C.Types.Base.fractionable td v1 /\
;   (forall (ghost_result: t).
;       (p1 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction td v1 p1 == ghost_result ==>
;       (forall (any_result: FStar.Ghost.erased t).
;           Pulse.C.Types.Base.mk_fraction td v1 p1 == any_result ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v1 p1) == any_result ==>
;               Pulse.C.Types.Base.fractionable td v2 /\
;               (forall (ghost_result: t).
;                   (p2 <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;                   Pulse.C.Types.Base.mk_fraction td v2 p2 == ghost_result ==>
;                   (forall (any_result: FStar.Ghost.erased t).
;                       Pulse.C.Types.Base.mk_fraction td v2 p2 == any_result ==>
;                       (forall (any_result: Pulse.Lib.Core.slprop).
;                           Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v2 p2) ==
;                           any_result ==>
;                           (forall (any_result: Pulse.Lib.Core.slprop).
;                               Pulse.C.Types.Base.pts_to r (Pulse.C.Types.Base.mk_fraction td v2 p2) **
;                               Pulse.Lib.Core.pure (Pulse.C.Types.Base.full td v1 /\
;                                   Pulse.C.Types.Base.full td v2) ==
;                               any_result ==>
;                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                   Pulse.C.Types.Base.pts_to r
;                                     (Pulse.C.Types.Base.mk_fraction td v1 p1) **
;                                   Pulse.C.Types.Base.pts_to r
;                                     (Pulse.C.Types.Base.mk_fraction td v2 p2) **
;                                   Pulse.Lib.Core.pure (Pulse.C.Types.Base.full td v1 /\
;                                       Pulse.C.Types.Base.full td v2) ==
;                                   any_result ==>
;                                   (forall (_: Prims.unit).
;                                       (* - Could not prove post-condition *)
;                                       Pulse.C.Types.Base.fractionable td v1 /\
;                                       (forall (ghost_result: t).
;                                           (p1 <=. 1.0R ==>
;                                             Pulse.C.Types.Base.fractionable td ghost_result) ==>
;                                           Pulse.C.Types.Base.mk_fraction td v1 p1 == ghost_result ==>
;                                           (forall (any_result: FStar.Ghost.erased t).
;                                               Pulse.C.Types.Base.mk_fraction td v1 p1 == any_result ==>
;                                               (forall (any_result: Pulse.Lib.Core.slprop).
;                                                   Pulse.C.Types.Base.pts_to r
;                                                     (Pulse.C.Types.Base.mk_fraction td v1 p1) ==
;                                                   any_result ==>
;                                                   Pulse.C.Types.Base.fractionable td v2 /\
;                                                   (forall (ghost_result: t).
;                                                       (p2 <=. 1.0R ==>
;                                                         Pulse.C.Types.Base.fractionable td
;                                                           ghost_result) ==>
;                                                       Pulse.C.Types.Base.mk_fraction td v2 p2 ==
;                                                       ghost_result ==>
;                                                       (forall (any_result: FStar.Ghost.erased t).
;                                                           Pulse.C.Types.Base.mk_fraction td v2 p2 ==
;                                                           any_result ==>
;                                                           (forall (any_result:
;                                                               Pulse.Lib.Core.slprop).
;                                                               Pulse.C.Types.Base.pts_to r
;                                                                 (Pulse.C.Types.Base.mk_fraction td
;                                                                     v2
;                                                                     p2) ==
;                                                               any_result ==>
;                                                               (Pulse.C.Types.Base.fractionable td v1 ==>
;                                                                 Pulse.C.Types.Base.fractionable td
;                                                                   v1 \/
;                                                                 Pulse.C.Types.Base.fractionable td
;                                                                   v1) /\
;                                                               (forall (any_result:
;                                                                   v1:
;                                                                   t
;                                                                     { Pulse.C.Types.Base.fractionable
;                                                                         td
;                                                                         v1 }).
;                                                                   v1 == any_result ==>
;                                                                   Pulse.C.Types.Base.fractionable td
;                                                                     v2 ==>
;                                                                   Pulse.C.Types.Base.fractionable td
;                                                                     v2 \/
;                                                                   Pulse.C.Types.Base.fractionable td
;                                                                     v2))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.fractional_permissions_theorem’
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
   ;; def=Pulse.C.Types.Base.fsti(338,0-351,6); use=Pulse.C.Types.Base.fsti(338,0-351,6)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))
       (HasType @x3 (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 @x0 @x1))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Pulse.C.Types.Base.ref @x0 @x1)))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(346,15-346,26)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,15-346,26)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,15-346,26)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,15-346,26)
         (Pulse.C.Types.Base.fractionable @x0 @x1 @x2)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(346,15-346,26)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(346,15-346,26)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(346,15-346,26)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(346,15-346,26)
             (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(346,15-346,26)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(346,15-346,26)
             (Pulse.C.Types.Base.fractionable @x0 @x1 @x7)))
           ;; def=Pulse.C.Types.Base.fsti(339,7-351,6); use=Pulse.C.Types.Base.fsti(339,7-351,6)
           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4) @x7))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (FStar.Ghost.erased U_zero @x0))
              ;; def=Pulse.C.Types.Base.fsti(118,61-346,36); use=Pulse.C.Types.Base.fsti(339,7-351,6)
              (= (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4)) @x8))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                 (=
                  (Pulse.C.Types.Base.pts_to
                   @x0
                   @x1
                   @x6
                   (FStar.Ghost.hide U_zero @x0 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4)))
                  @x9))
                ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                (and
                 ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                 (or
                  label_2
                  ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                  (Valid
                   ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                   (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
                 ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 @x0)
                     ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                     (implies
                      ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                       (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                      ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                      (Valid
                       ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(346,50-346,61)
                       (Pulse.C.Types.Base.fractionable @x0 @x1 @x10)))
                     ;; def=Pulse.C.Types.Base.fsti(339,7-351,6); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                     (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5) @x10))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 (FStar.Ghost.erased U_zero @x0))
                        ;; def=Pulse.C.Types.Base.fsti(118,61-346,71); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                        (=
                         (FStar.Ghost.hide
                          U_zero
                          @x0
                          (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5))
                         @x11))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 Pulse.Lib.Core.slprop)
                           ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                           (=
                            (Pulse.C.Types.Base.pts_to
                             @x0
                             @x1
                             @x6
                             (FStar.Ghost.hide
                              U_zero
                              @x0
                              (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)))
                            @x12))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 Pulse.Lib.Core.slprop)
                              ;; def=Pulse.Lib.Core.fsti(87,14-87,15); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                              (=
                               (Pulse.Lib.Core.op_Star_Star
                                (Pulse.C.Types.Base.pts_to
                                 @x0
                                 @x1
                                 @x6
                                 (FStar.Ghost.hide
                                  U_zero
                                  @x0
                                  (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)))
                                (Pulse.Lib.Core.pure
                                 (Prims.l_and
                                  (Pulse.C.Types.Base.full @x0 @x1 @x2)
                                  (Pulse.C.Types.Base.full @x0 @x1 @x3))))
                               @x13))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                             (forall ((@x14 Term))
                              (! (implies
                                (and
                                 (HasType @x14 Pulse.Lib.Core.slprop)
                                 ;; def=Pulse.Lib.Core.fsti(459,5-459,8); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                                 (=
                                  (Pulse.Lib.Core.op_Star_Star
                                   (Pulse.C.Types.Base.pts_to
                                    @x0
                                    @x1
                                    @x6
                                    (FStar.Ghost.hide
                                     U_zero
                                     @x0
                                     (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4)))
                                   (Pulse.Lib.Core.op_Star_Star
                                    (Pulse.C.Types.Base.pts_to
                                     @x0
                                     @x1
                                     @x6
                                     (FStar.Ghost.hide
                                      U_zero
                                      @x0
                                      (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)))
                                    (Pulse.Lib.Core.pure
                                     (Prims.l_and
                                      (Pulse.C.Types.Base.full @x0 @x1 @x2)
                                      (Pulse.C.Types.Base.full @x0 @x1 @x3)))))
                                  @x14))
                                ;; def=Pulse.C.Types.Base.fsti(339,7-351,6); use=Pulse.C.Types.Base.fsti(339,7-351,6)
                                (forall ((@x15 Term))
                                 (! (implies
                                   (HasType @x15 Prims.unit)
                                   ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                   (and
                                    ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                    (or
                                     label_3
                                     ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                     (Valid
                                      ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                      (Pulse.C.Types.Base.fractionable @x0 @x1 @x2)))
                                    ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                    (forall ((@x16 Term))
                                     (! (implies
                                       (and
                                        (HasType @x16 @x0)
                                        ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                        (implies
                                         ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                         (Valid
                                          ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                          (FStar.Real.op_Less_Equals_Dot @x4 (BoxReal 1.0)))
                                         ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                         (Valid
                                          ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(349,24-349,35)
                                          (Pulse.C.Types.Base.fractionable @x0 @x1 @x16)))
                                        ;; def=Pulse.C.Types.Base.fsti(349,14-351,5); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                        (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4) @x16))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                       (forall ((@x17 Term))
                                        (! (implies
                                          (and
                                           (HasType @x17 (FStar.Ghost.erased U_zero @x0))
                                           ;; def=Pulse.C.Types.Base.fsti(118,61-349,45); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                           (=
                                            (FStar.Ghost.hide
                                             U_zero
                                             @x0
                                             (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4))
                                            @x17))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                          (forall ((@x18 Term))
                                           (! (implies
                                             (and
                                              (HasType @x18 Pulse.Lib.Core.slprop)
                                              ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                              (=
                                               (Pulse.C.Types.Base.pts_to
                                                @x0
                                                @x1
                                                @x6
                                                (FStar.Ghost.hide
                                                 U_zero
                                                 @x0
                                                 (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x2 @x4)))
                                               @x18))
                                             ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                             (and
                                              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                              (or
                                               label_4
                                               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                               (Valid
                                                ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                (Pulse.C.Types.Base.fractionable @x0 @x1 @x3)))
                                              ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                              (forall ((@x19 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x19 @x0)
                                                  ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                  (implies
                                                   ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                   (Valid
                                                    ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                    (FStar.Real.op_Less_Equals_Dot @x5 (BoxReal 1.0)))
                                                   ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                   (Valid
                                                    ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(349,59-349,70)
                                                    (Pulse.C.Types.Base.fractionable @x0 @x1 @x19)))
                                                  ;; def=Pulse.C.Types.Base.fsti(349,14-351,5); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                                  (=
                                                   (Pulse.C.Types.Base.mk_fraction @x0 @x1 @x3 @x5)
                                                   @x19))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                                 (forall ((@x20 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x20 (FStar.Ghost.erased U_zero @x0))
                                                     ;; def=Pulse.C.Types.Base.fsti(118,61-349,80); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                                     (=
                                                      (FStar.Ghost.hide
                                                       U_zero
                                                       @x0
                                                       (Pulse.C.Types.Base.mk_fraction
                                                        @x0
                                                        @x1
                                                        @x3
                                                        @x5))
                                                      @x20))
                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                                    (forall ((@x21 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x21 Pulse.Lib.Core.slprop)
                                                        ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(349,14-351,5)
                                                        (=
                                                         (Pulse.C.Types.Base.pts_to
                                                          @x0
                                                          @x1
                                                          @x6
                                                          (FStar.Ghost.hide
                                                           U_zero
                                                           @x0
                                                           (Pulse.C.Types.Base.mk_fraction
                                                            @x0
                                                            @x1
                                                            @x3
                                                            @x5)))
                                                         @x21))
                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.Base.fsti(349,89-351,5)
                                                       (and
                                                        (implies
                                                         ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                         (Valid
                                                          ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                          (Pulse.C.Types.Base.fractionable
                                                           @x0
                                                           @x1
                                                           @x2))
                                                         ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                         (or
                                                          label_5
                                                          ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                          (Valid
                                                           ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                           (Pulse.C.Types.Base.fractionable
                                                            @x0
                                                            @x1
                                                            @x2))
                                                          ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                          (Valid
                                                           ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,6-350,8)
                                                           (Pulse.C.Types.Base.fractionable
                                                            @x0
                                                            @x1
                                                            @x2))))
                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(349,89-351,5)
                                                        (forall ((@x22 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x22
                                                             (Tm_refine_ffc00121b6541d95c2aa627eb583ffd5
                                                              @x0
                                                              @x1))
                                                            ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.Base.fsti(349,89-351,5)
                                                            (= @x2 @x22)
                                                            ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                            (Valid
                                                             ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                             (Pulse.C.Types.Base.fractionable
                                                              @x0
                                                              @x1
                                                              @x3)))
                                                           ;; def=Pulse.C.Types.Base.fsti(341,11-342,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                           (or
                                                            label_6
                                                            ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                            (Valid
                                                             ;; def=Pulse.C.Types.Base.fsti(341,11-341,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                             (Pulse.C.Types.Base.fractionable
                                                              @x0
                                                              @x1
                                                              @x3))
                                                            ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                            (Valid
                                                             ;; def=Pulse.C.Types.Base.fsti(342,11-342,29); use=Pulse.C.Types.Base.fsti(350,12-350,14)
                                                             (Pulse.C.Types.Base.fractionable
                                                              @x0
                                                              @x1
                                                              @x3))))
                                                          :qid @query.16))))
                                                      :qid @query.15)))
                                                   :qid @query.14)))
                                                :qid @query.13))))
                                            :qid @query.12)))
                                         :qid @query.11)))
                                      :qid @query.10))))
                                  :qid @query.9)))
                               :qid @query.8)))
                            :qid @query.7)))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Base.fractional_permissions_theorem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(357,2-357,69); use=Pulse.C.Types.Base.fsti(357,2-357,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
  :named refinement_kinding_Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(357,2-357,69); use=Pulse.C.Types.Base.fsti(357,2-357,69)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero @x2))
      ;; def=Pulse.C.Types.Base.fsti(357,28-357,41); use=Pulse.C.Types.Base.fsti(357,28-357,41)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(357,28-357,41); use=Pulse.C.Types.Base.fsti(357,28-357,41)
       (Pulse.C.Types.Base.full @x2 @x3 (FStar.Ghost.reveal U_zero @x2 @x1)))
      ;; def=Pulse.C.Types.Base.fsti(357,45-357,66); use=Pulse.C.Types.Base.fsti(357,45-357,66)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(357,45-357,66); use=Pulse.C.Types.Base.fsti(357,45-357,66)
       (Pulse.C.Types.Base.fractionable @x2 @x3 (FStar.Ghost.reveal U_zero @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
  :named refinement_interpretation_Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
; haseq for Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(357,2-357,69); use=Pulse.C.Types.Base.fsti(357,2-357,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x0 @x1))))
    :qid haseqTm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
  :named haseqTm_refine_0becc66b4c6b7b0940ac5445f5ea7018))
(declare-fun Tm_refine_43437ec950619acec1b43cbc2b31c701 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(359,2-359,44); use=Pulse.C.Types.Base.fsti(359,2-359,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_43437ec950619acec1b43cbc2b31c701))
  :named refinement_kinding_Tm_refine_43437ec950619acec1b43cbc2b31c701))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(359,2-359,44); use=Pulse.C.Types.Base.fsti(359,2-359,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero @x2))
      ;; def=Pulse.C.Types.Base.fsti(359,28-359,41); use=Pulse.C.Types.Base.fsti(359,28-359,41)
      (Valid
       ;; def=Pulse.C.Types.Base.fsti(359,28-359,41); use=Pulse.C.Types.Base.fsti(359,28-359,41)
       (Pulse.C.Types.Base.full @x2 @x3 (FStar.Ghost.reveal U_zero @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_43437ec950619acec1b43cbc2b31c701))
  :named refinement_interpretation_Tm_refine_43437ec950619acec1b43cbc2b31c701))
; haseq for Tm_refine_43437ec950619acec1b43cbc2b31c701
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.Base.fsti(359,2-359,44); use=Pulse.C.Types.Base.fsti(359,2-359,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x0 @x1))))
    :qid haseqTm_refine_43437ec950619acec1b43cbc2b31c701))
  :named haseqTm_refine_43437ec950619acec1b43cbc2b31c701))
; Encoding query formula : forall (t: Type0)
;   (td: Pulse.C.Types.Base.typedef t)
;   (v_src:
;   FStar.Ghost.erased t
;     {Pulse.C.Types.Base.full td v_src /\ Pulse.C.Types.Base.fractionable td v_src})
;   (p_src: PulseCore.FractionalPermission.perm)
;   (v_dst: FStar.Ghost.erased t {Pulse.C.Types.Base.full td v_dst})
;   (src: Pulse.C.Types.Base.ref td)
;   (dst: Pulse.C.Types.Base.ref td)
;   (any_result: t).
;   v_src == any_result ==>
;   Pulse.C.Types.Base.fractionable td v_src /\
;   (forall (ghost_result: t).
;       (p_src <=. 1.0R ==> Pulse.C.Types.Base.fractionable td ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction td v_src p_src == ghost_result ==>
;       (forall (any_result: FStar.Ghost.erased t).
;           Pulse.C.Types.Base.mk_fraction td v_src p_src == any_result ==>
;           (forall (any_result: Pulse.Lib.Core.slprop).
;               Pulse.C.Types.Base.pts_to src (Pulse.C.Types.Base.mk_fraction td v_src p_src) ==
;               any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.C.Types.Base.pts_to src (Pulse.C.Types.Base.mk_fraction td v_src p_src) **
;                   Pulse.C.Types.Base.pts_to dst v_dst ==
;                   any_result ==>
;                   (forall (_: Prims.unit).
;                       (* - Could not prove post-condition *)
;                       forall (any_result: t).
;                         v_src == any_result ==> Pulse.C.Types.Base.fractionable td v_src)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.Base.copy’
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
   ;; def=Pulse.C.Types.Base.fsti(354,0-364,74); use=Pulse.C.Types.Base.fsti(354,0-364,74)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.Base.typedef @x0))
       (HasType @x2 (Tm_refine_0becc66b4c6b7b0940ac5445f5ea7018 @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Tm_refine_43437ec950619acec1b43cbc2b31c701 @x0 @x1))
       (HasType @x5 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x6 (Pulse.C.Types.Base.ref @x0 @x1))
       (HasType @x7 @x0)
       ;; def=Pulse.C.Types.Base.fsti(38,45-357,9); use=Pulse.C.Types.Base.fsti(355,7-364,74)
       (= (FStar.Ghost.reveal U_zero @x0 @x2) @x7))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.Base.fsti(363,17-363,28)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(363,17-363,28)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(363,17-363,28)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(363,17-363,28)
         (Pulse.C.Types.Base.fractionable @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x2))))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.Base.fsti(363,17-363,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.Base.fsti(363,17-363,28)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(363,17-363,28)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.Base.fsti(363,17-363,28)
             (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(363,17-363,28)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.Base.fsti(363,17-363,28)
             (Pulse.C.Types.Base.fractionable @x0 @x1 @x8)))
           ;; def=Pulse.C.Types.Base.fsti(355,7-364,74); use=Pulse.C.Types.Base.fsti(355,7-364,74)
           (= (Pulse.C.Types.Base.mk_fraction @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x2) @x3) @x8))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(355,7-364,74)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 (FStar.Ghost.erased U_zero @x0))
              ;; def=Pulse.C.Types.Base.fsti(118,61-363,44); use=Pulse.C.Types.Base.fsti(355,7-364,74)
              (=
               (FStar.Ghost.hide
                U_zero
                @x0
                (Pulse.C.Types.Base.mk_fraction @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x2) @x3))
               @x9))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(355,7-364,74)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 Pulse.Lib.Core.slprop)
                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.Base.fsti(355,7-364,74)
                 (=
                  (Pulse.C.Types.Base.pts_to
                   @x0
                   @x1
                   @x5
                   (FStar.Ghost.hide
                    U_zero
                    @x0
                    (Pulse.C.Types.Base.mk_fraction @x0 @x1 (FStar.Ghost.reveal U_zero @x0 @x2) @x3)))
                  @x10))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(355,7-364,74)
                (forall ((@x11 Term))
                 (! (implies
                   (and
                    (HasType @x11 Pulse.Lib.Core.slprop)
                    ;; def=Pulse.Lib.Core.fsti(220,22-220,25); use=Pulse.C.Types.Base.fsti(355,7-364,74)
                    (=
                     (Pulse.Lib.Core.op_Star_Star
                      (Pulse.C.Types.Base.pts_to
                       @x0
                       @x1
                       @x5
                       (FStar.Ghost.hide
                        U_zero
                        @x0
                        (Pulse.C.Types.Base.mk_fraction
                         @x0
                         @x1
                         (FStar.Ghost.reveal U_zero @x0 @x2)
                         @x3)))
                      (Pulse.C.Types.Base.pts_to @x0 @x1 @x6 @x4))
                     @x11))
                   ;; def=Pulse.C.Types.Base.fsti(355,7-364,74); use=Pulse.C.Types.Base.fsti(355,7-364,74)
                   (forall ((@x12 Term))
                    (! (implies
                      (HasType @x12 Prims.unit)
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.Base.fsti(364,14-364,73)
                      (forall ((@x13 Term))
                       (! (implies
                         (and
                          (HasType @x13 @x0)
                          ;; def=Pulse.C.Types.Base.fsti(38,45-357,9); use=Pulse.C.Types.Base.fsti(364,14-364,73)
                          (= (FStar.Ghost.reveal U_zero @x0 @x2) @x13))
                         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(364,26-364,37)
                         (or
                          label_2
                          ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(364,26-364,37)
                          (Valid
                           ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.Base.fsti(364,26-364,37)
                           (Pulse.C.Types.Base.fractionable
                            @x0
                            @x1
                            (FStar.Ghost.reveal U_zero @x0 @x2)))))
                        :qid @query.6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.C.Types.Base.copy, 1)
; STATUS: unsat
