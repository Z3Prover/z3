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
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun FStar.Set.singleton (Term Term) Term)
(declare-fun FStar.Set.union (Term Term Term) Term)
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
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.C.Types.UserStruct.nonempty_set (Term) Term)
(declare-fun Pulse.C.Types.UserStruct.set_def (Term Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_95328c3237c91881a7ae743a692cd007 (Term) Term)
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
; Equation for Pulse.C.Types.UserStruct.nonempty_set
;;; Fact-ids: Name Pulse.C.Types.UserStruct.nonempty_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(36,4-36,16); use=Pulse.C.Types.UserStruct.fsti(36,4-36,16)
  (forall ((@x0 Term))
   (! (=
     (Pulse.C.Types.UserStruct.nonempty_set @x0)
     (Tm_refine_95328c3237c91881a7ae743a692cd007 @x0))
    :pattern ((Pulse.C.Types.UserStruct.nonempty_set @x0))
    :qid equation_Pulse.C.Types.UserStruct.nonempty_set))
  :named equation_Pulse.C.Types.UserStruct.nonempty_set))
; Equation for Pulse.C.Types.UserStruct.set_def
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(28,4-28,11); use=Pulse.C.Types.UserStruct.fsti(28,4-28,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.C.Types.UserStruct.set_def @x0 @x1 @x2) (FStar.Set.mem @x0 @x2 @x1))
    :pattern ((Pulse.C.Types.UserStruct.set_def @x0 @x1 @x2))
    :qid equation_Pulse.C.Types.UserStruct.set_def))
  :named equation_Pulse.C.Types.UserStruct.set_def))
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
; haseq for Tm_refine_95328c3237c91881a7ae743a692cd007
;;; Fact-ids: Name Pulse.C.Types.UserStruct.nonempty_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(37,2-37,51); use=Pulse.C.Types.UserStruct.fsti(37,2-37,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_95328c3237c91881a7ae743a692cd007 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Set.set @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_95328c3237c91881a7ae743a692cd007 @x0))))
    :qid haseqTm_refine_95328c3237c91881a7ae743a692cd007))
  :named haseqTm_refine_95328c3237c91881a7ae743a692cd007))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
;;; Fact-ids: Name Pulse.C.Types.UserStruct.nonempty_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(37,2-37,51); use=Pulse.C.Types.UserStruct.fsti(37,2-37,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95328c3237c91881a7ae743a692cd007 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Set.set @x2))
      ;; def=Pulse.C.Types.UserStruct.fsti(37,18-37,48); use=Pulse.C.Types.UserStruct.fsti(37,18-37,48)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 @x2)
         ;; def=Pulse.C.Types.UserStruct.fsti(37,29-37,48); use=Pulse.C.Types.UserStruct.fsti(37,29-37,48)
         (= (Pulse.C.Types.UserStruct.set_def @x2 @x1 @x3) (BoxBool true)))
        :qid refinement_interpretation_Tm_refine_95328c3237c91881a7ae743a692cd007.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95328c3237c91881a7ae743a692cd007 @x2)))
    :qid refinement_interpretation_Tm_refine_95328c3237c91881a7ae743a692cd007))
  :named refinement_interpretation_Tm_refine_95328c3237c91881a7ae743a692cd007))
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
;;; Fact-ids: Name Pulse.C.Types.UserStruct.nonempty_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(37,2-37,51); use=Pulse.C.Types.UserStruct.fsti(37,2-37,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_95328c3237c91881a7ae743a692cd007 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_95328c3237c91881a7ae743a692cd007 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_95328c3237c91881a7ae743a692cd007))
  :named refinement_kinding_Tm_refine_95328c3237c91881a7ae743a692cd007))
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
;;; Fact-ids: Name Pulse.C.Types.UserStruct.nonempty_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(36,4-36,16); use=Pulse.C.Types.UserStruct.fsti(36,4-36,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (Pulse.C.Types.UserStruct.nonempty_set @x0) (Tm_type U_zero)))
    :pattern ((Pulse.C.Types.UserStruct.nonempty_set @x0))
    :qid typing_Pulse.C.Types.UserStruct.nonempty_set))
  :named typing_Pulse.C.Types.UserStruct.nonempty_set))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(28,4-28,11); use=Pulse.C.Types.UserStruct.fsti(28,4-28,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)) (HasType @x2 @x0))
     (HasType (Pulse.C.Types.UserStruct.set_def @x0 @x1 @x2) Prims.bool))
    :pattern ((Pulse.C.Types.UserStruct.set_def @x0 @x1 @x2))
    :qid typing_Pulse.C.Types.UserStruct.set_def))
  :named typing_Pulse.C.Types.UserStruct.set_def))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Prims.eqtype) (q: FStar.Set.set t) (a: t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (Pulse.C.Types.UserStruct.nonempty_set t)).
;     (forall (pure_result: Pulse.C.Types.UserStruct.nonempty_set t).
;         (forall (x: t). {:pattern FStar.Set.mem x pure_result}
;             FStar.Set.mem x pure_result == (x = a || FStar.Set.mem x q)) ==>
;         p pure_result) ==>
;     (exists (x: t).
;         Pulse.C.Types.UserStruct.set_def (FStar.Set.union q (FStar.Set.singleton a)) x == true) /\
;     (forall (return_val: Pulse.C.Types.UserStruct.nonempty_set t).
;         return_val == FStar.Set.union q (FStar.Set.singleton a) ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let set_snoc’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero (Pulse.C.Types.UserStruct.nonempty_set @x0)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 (Pulse.C.Types.UserStruct.nonempty_set @x0)))
              ;; def=Pulse.C.Types.UserStruct.fsti(44,4-44,99); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=Pulse.C.Types.UserStruct.fsti(44,49-44,98); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
                 (or
                  label_2
                  ;; def=Pulse.C.Types.UserStruct.fsti(44,49-44,98); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
                  (=
                   (FStar.Set.mem @x0 @x5 @x4)
                   (Prims.op_BarBar (Prims.op_Equality @x0 @x5 @x2) (FStar.Set.mem @x0 @x5 @x1)))))
                :pattern ((FStar.Set.mem @x0 @x5 @x4))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
         (and
          ;; def=Pulse.C.Types.UserStruct.fsti(37,18-37,48); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
          (or
           label_3
           ;; def=Pulse.C.Types.UserStruct.fsti(37,18-37,48); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
           (exists ((@x4 Term))
            (! (and
              (HasType @x4 @x0)
              ;; def=Pulse.C.Types.UserStruct.fsti(37,29-37,48); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (=
               (Pulse.C.Types.UserStruct.set_def
                @x0
                (FStar.Set.union @x0 @x1 (FStar.Set.singleton @x0 @x2))
                @x4)
               (BoxBool true)))
             :qid @query.4)))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Pulse.C.Types.UserStruct.nonempty_set @x0))
              ;; def=Prims.fst(322,26-322,41); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (= @x4 (FStar.Set.union @x0 @x1 (FStar.Set.singleton @x0 @x2))))
             ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=Pulse.C.Types.UserStruct.fsti(46,2-46,43)
              (ApplyTT @x3 @x4)))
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

; QUERY ID: (Pulse.C.Types.UserStruct.set_snoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.string () Term)
(declare-fun Pulse.C.Types.UserStruct.field_t (Term) Term)
(declare-fun Tm_refine_fb41605e255cfe22dc4c0998102c435a (Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Equation for Pulse.C.Types.UserStruct.field_t
;;; Fact-ids: Name Pulse.C.Types.UserStruct.field_t; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-49,11); use=Pulse.C.Types.UserStruct.fsti(49,4-49,11)
  (forall ((@x0 Term))
   (! (= (Pulse.C.Types.UserStruct.field_t @x0) (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x0))
    :pattern ((Pulse.C.Types.UserStruct.field_t @x0))
    :qid equation_Pulse.C.Types.UserStruct.field_t))
  :named equation_Pulse.C.Types.UserStruct.field_t))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_fb41605e255cfe22dc4c0998102c435a
;;; Fact-ids: Name Pulse.C.Types.UserStruct.field_t; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(50,2-50,29); use=Pulse.C.Types.UserStruct.fsti(50,2-50,29)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x0)))
     (Valid (Prims.hasEq U_zero Prims.string)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x0))))
    :qid haseqTm_refine_fb41605e255cfe22dc4c0998102c435a))
  :named haseqTm_refine_fb41605e255cfe22dc4c0998102c435a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.field_t; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(50,2-50,29); use=Pulse.C.Types.UserStruct.fsti(50,2-50,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.string)
      ;; def=Pulse.C.Types.UserStruct.fsti(50,15-50,26); use=Pulse.C.Types.UserStruct.fsti(50,15-50,26)
      (BoxBool_proj_0 (FStar.Set.mem Prims.string @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x2)))
    :qid refinement_interpretation_Tm_refine_fb41605e255cfe22dc4c0998102c435a))
  :named refinement_interpretation_Tm_refine_fb41605e255cfe22dc4c0998102c435a))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.UserStruct.field_t; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(50,2-50,29); use=Pulse.C.Types.UserStruct.fsti(50,2-50,29)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fb41605e255cfe22dc4c0998102c435a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fb41605e255cfe22dc4c0998102c435a))
  :named refinement_kinding_Tm_refine_fb41605e255cfe22dc4c0998102c435a))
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
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.field_t; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-49,11); use=Pulse.C.Types.UserStruct.fsti(49,4-49,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Set.set Prims.string))
     (HasType (Pulse.C.Types.UserStruct.field_t @x0) Prims.eqtype))
    :pattern ((Pulse.C.Types.UserStruct.field_t @x0))
    :qid typing_Pulse.C.Types.UserStruct.field_t))
  :named typing_Pulse.C.Types.UserStruct.field_t))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.string) (s: FStar.Set.set Prims.string).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Set.mem x s /\
;     (forall (pure_result: Prims.unit).
;         (exists (x: Pulse.C.Types.UserStruct.field_t s). Prims.l_True) ==> p pure_result) ==>
;     FStar.Set.mem x s /\
;     (forall (any_result: Prims.string).
;         x == any_result ==>
;         (forall (pure_result: Prims.unit).
;             (exists (x: Pulse.C.Types.UserStruct.field_t s). Prims.l_True) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let nonempty_set_nonempty_type’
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
      (and (HasType @x0 Prims.string) (HasType @x1 (FStar.Set.set Prims.string)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.C.Types.UserStruct.fsti(66,12-66,27); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
          (BoxBool_proj_0 (FStar.Set.mem Prims.string @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.C.Types.UserStruct.fsti(67,11-67,41); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
              (or
               label_2
               ;; def=Pulse.C.Types.UserStruct.fsti(67,11-67,41); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
               (exists ((@x4 Term))
                (! (HasType @x4 (Pulse.C.Types.UserStruct.field_t @x1)) :qid @query.3))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
         (and
          ;; def=Pulse.C.Types.UserStruct.fsti(50,15-50,26); use=Pulse.C.Types.UserStruct.fsti(68,54-68,55)
          (or
           label_3
           ;; def=Pulse.C.Types.UserStruct.fsti(50,15-50,26); use=Pulse.C.Types.UserStruct.fsti(68,54-68,55)
           (BoxBool_proj_0 (FStar.Set.mem Prims.string @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.string)
              ;; def=FStar.Classical.fsti(310,46-310,53); use=Pulse.C.Types.UserStruct.fsti(68,2-68,55)
              (= @x0 @x3))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.UserStruct.fsti(68,12-68,24)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.Classical.fsti(311,44-311,64); use=Pulse.C.Types.UserStruct.fsti(68,12-68,24)
                 (exists ((@x5 Term))
                  (! (HasType @x5 (Pulse.C.Types.UserStruct.field_t @x1)) :qid @query.6)))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,12-68,24)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(68,12-68,24)
                 (ApplyTT @x2 @x4)))
               :qid @query.5)))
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

; QUERY ID: (Pulse.C.Types.UserStruct.nonempty_set_nonempty_type, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Pulse.C.Types.Base.typedef (Term) Term)
; Constructor
(declare-fun Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t (Term Term Term Term) Term)
; Projector
(declare-fun Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_nonempty (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef (Term) Term)
; Projector
(declare-fun Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t (Term) Term)
(declare-fun
 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type
 (Term Term)
 Term)
(declare-fun Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok () Term)
; Constructor
(declare-fun Pulse.C.Types.Struct.Aux.field_description_gen_t (Term) Term)
; token
(declare-fun Pulse.C.Types.Struct.Aux.field_description_gen_t@tok () Term)
; Constructor
(declare-fun
 Pulse.C.Types.UserStruct.Mkstruct_def
 (Universe Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@0 (Term) Universe)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@extensionality (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@fields (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@get (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@get_mk (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@mk (Term) Term)
; Projector
(declare-fun Pulse.C.Types.UserStruct.Mkstruct_def_@t (Term) Term)
(declare-fun
 Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
 (Universe Term Term)
 Term)
(declare-fun Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields (Universe Term Term) Term)
; Constructor
(declare-fun Pulse.C.Types.UserStruct.struct_def (Universe Term) Term)
; token
(declare-fun Pulse.C.Types.UserStruct.struct_def@tok (Universe) Term)
; _: field_t -> Type0
(declare-fun Tm_arrow_0553650af713612dba0a4f43354e9231 (Term) Term)
; projectee: field_description_gen_t field_t -> _: field_t -> Type0
(declare-fun Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a () Term)
; f: field_t fields -> Lemma (ensures get x1 f == get x2 f)
(declare-fun Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 (Term Term Term Term) Term)
; f: field_t fields -> field_desc.fd_type f
(declare-fun Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c (Term Term) Term)
; phi: (f: field_t fields -> field_desc.fd_type f) -> f: field_t fields   -> Lemma (ensures get (mk phi) f == phi f)
(declare-fun Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 (Term Term Term Term) Term)
; x1: t -> x2: t -> _: (f: field_t fields -> Lemma (ensures get x1 f == get x2 f))   -> Lemma (ensures x1 == x2)
(declare-fun Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa (Term Term Term Universe) Term)
; _: t -> f: field_t fields -> field_desc.fd_type f
(declare-fun Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f (Term Term Term Universe) Term)
; s: field_t -> Pulse.C.Types.Base.typedef (fd_type s)
(declare-fun Tm_arrow_97a980d1bc43266c3e277b98466b5051 (Term Term) Term)
; _: (f: field_t fields -> field_desc.fd_type f) -> t
(declare-fun Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec (Term Term Term Universe) Term)
(declare-fun Tm_refine_06233b85c5209c206d8259740ab0bd1f (Universe Term Term) Term)
(declare-fun Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 (Term Term Term Term) Term)
(declare-fun Tm_refine_144954efea9b39b9752756d122b4bec9 (Term) Term)
(declare-fun Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b (Term Term Term Term) Term)
; Discriminator definition
(define-fun is-Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t
    (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t __@x0)
    (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_nonempty __@x0)
    (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type __@x0)
    (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef __@x0)))))
; Discriminator definition
(define-fun is-Pulse.C.Types.UserStruct.Mkstruct_def ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 140)
  (=
   __@x0
   (Pulse.C.Types.UserStruct.Mkstruct_def
    (Pulse.C.Types.UserStruct.Mkstruct_def_@0 __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@t __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@fields __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@mk __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@get __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@get_mk __@x0)
    (Pulse.C.Types.UserStruct.Mkstruct_def_@extensionality __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! (Valid
   (ApplyTT
    __uu__PartialApp
    Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok))
  :named @kick_partial_app_09b79a34de1e0a561a8e018a94328bec))
; interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-12,28); use=Pulse.C.Types.Struct.Aux.fsti(12,12-12,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1))
     (and
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-12,28); use=Pulse.C.Types.Struct.Aux.fsti(12,12-12,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1)))
    :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
; interpretation_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a)
     (and
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-12,28)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a))
    :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a))
  :named Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a))
; interpretation_Tm_arrow_97a980d1bc43266c3e277b98466b5051
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(13,19-13,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x1 @x2))
     (and
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(13,19-13,56)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType (ApplyTT @x0 @x3) (Pulse.C.Types.Base.typedef (ApplyTT @x2 @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_97a980d1bc43266c3e277b98466b5051.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x1 @x2)))
    :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_97a980d1bc43266c3e277b98466b5051))
  :named Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_97a980d1bc43266c3e277b98466b5051))
; interpretation_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,45-62,92); use=Pulse.C.Types.UserStruct.fsti(62,45-62,92)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(62,45-62,92); use=Pulse.C.Types.UserStruct.fsti(62,45-62,92)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Pulse.C.Types.UserStruct.field_t @x1))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x2 @x3 @x5 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 @x1 @x2 @x3 @x4)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8))
; interpretation_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x1 @x2))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.C.Types.UserStruct.field_t @x1))
         (HasType
          (ApplyTT @x0 @x3)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t @x1))
            @x2)
           @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x1 @x2)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c))
; interpretation_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(60,21-61,29); use=Pulse.C.Types.UserStruct.fsti(60,21-61,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x1 @x2 @x3 @x4))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(60,21-61,29); use=Pulse.C.Types.UserStruct.fsti(60,21-61,29)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x1 @x2))
          (HasType @x6 (Pulse.C.Types.UserStruct.field_t @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(60,21-61,29); use=Pulse.C.Types.UserStruct.fsti(60,21-61,29)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x1 @x2 @x3 @x4)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7))
; interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-62,113); use=Pulse.C.Types.UserStruct.fsti(62,23-62,113)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x1 @x2 @x3 @u4))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-62,113); use=Pulse.C.Types.UserStruct.fsti(62,23-62,113)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 @x1)
          (HasType @x7 (Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 @x2 @x3 @x5 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-62,113); use=Pulse.C.Types.UserStruct.fsti(62,23-62,113)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa.2))
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-62,113); use=Pulse.C.Types.UserStruct.fsti(62,23-62,113)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x1 @x2 @x3 @u4)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa))
; interpretation_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(59,8-59,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x1 @x2 @x3 @u4))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(59,8-59,62)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Pulse.C.Types.UserStruct.field_t @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t @x2))
            @x3)
           @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(59,8-59,62)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x1 @x2 @x3 @u4)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f))
; interpretation_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x1 @x2 @x3 @u4))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,66)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x1 @x2))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x1 @x2 @x3 @u4)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 113 (Term_constr_id (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
  :named constructor_distinct_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term))
   (! (= 101 (Term_constr_id (Pulse.C.Types.Struct.Aux.field_description_gen_t @x0)))
    :pattern ((Pulse.C.Types.Struct.Aux.field_description_gen_t @x0))
    :qid constructor_distinct_Pulse.C.Types.Struct.Aux.field_description_gen_t))
  :named constructor_distinct_Pulse.C.Types.Struct.Aux.field_description_gen_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     140
     (Term_constr_id (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_Pulse.C.Types.UserStruct.Mkstruct_def))
  :named constructor_distinct_Pulse.C.Types.UserStruct.Mkstruct_def))
; Constructor distinct
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 116 (Term_constr_id (Pulse.C.Types.UserStruct.struct_def @u0 @x1)))
    :pattern ((Pulse.C.Types.UserStruct.struct_def @u0 @x1))
    :qid constructor_distinct_Pulse.C.Types.UserStruct.struct_def))
  :named constructor_distinct_Pulse.C.Types.UserStruct.struct_def))
; data constructor typing elim
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
      (Pulse.C.Types.Struct.Aux.field_description_gen_t @x5))
     (and
      (HasTypeFuel @u0 @x5 Prims.eqtype)
      (HasTypeFuel @u0 @x2 (Tm_refine_144954efea9b39b9752756d122b4bec9 @x5))
      (HasTypeFuel @u0 @x3 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x5))
      (HasTypeFuel @u0 @x4 (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x5 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
       (Pulse.C.Types.Struct.Aux.field_description_gen_t @x5)))
    :qid data_elim_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
  :named data_elim_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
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
      (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Pulse.C.Types.UserStruct.struct_def @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Set.set Prims.string))
      (HasTypeFuel
       @u0
       @x4
       (Pulse.C.Types.Struct.Aux.field_description_gen_t (Pulse.C.Types.UserStruct.field_t @x3)))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x3 @x4 @x9 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x9 @x3 @x4 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x3 @x4 @x6 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x9 @x3 @x6 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Pulse.C.Types.UserStruct.struct_def @u1 @x9)))
    :qid data_elim_Pulse.C.Types.UserStruct.Mkstruct_def))
  :named data_elim_Pulse.C.Types.UserStruct.Mkstruct_def))
; data constructor typing intro
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.eqtype)
      (HasTypeFuel @u0 @x2 (Tm_refine_144954efea9b39b9752756d122b4bec9 @x1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x1 @x3)))
     (HasTypeFuel
      @u0
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
      (Pulse.C.Types.Struct.Aux.field_description_gen_t @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
       (Pulse.C.Types.Struct.Aux.field_description_gen_t @x1)))
    :qid data_typing_intro_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t@tok))
  :named data_typing_intro_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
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
      (HasTypeFuel @u0 @x3 (FStar.Set.set Prims.string))
      (HasTypeFuel
       @u0
       @x4
       (Pulse.C.Types.Struct.Aux.field_description_gen_t (Pulse.C.Types.UserStruct.field_t @x3)))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x3 @x4 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x2 @x3 @x4 @u1))
      (HasTypeFuel @u0 @x7 (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x3 @x4 @x6 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x2 @x3 @x6 @u1)))
     (HasTypeFuel
      @u0
      (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Pulse.C.Types.UserStruct.struct_def @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Pulse.C.Types.UserStruct.struct_def @u1 @x2)))
    :qid data_typing_intro_Pulse.C.Types.UserStruct.Mkstruct_def@tok))
  :named data_typing_intro_Pulse.C.Types.UserStruct.Mkstruct_def@tok))
; fresh token
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! (= 102 (Term_constr_id Pulse.C.Types.Struct.Aux.field_description_gen_t@tok))
  :named fresh_token_Pulse.C.Types.Struct.Aux.field_description_gen_t@tok))
; fresh token
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe))
   (! (= 117 (Term_constr_id (Pulse.C.Types.UserStruct.struct_def@tok @u0)))
    :pattern ((Pulse.C.Types.UserStruct.struct_def@tok @u0))
    :qid fresh_token_Pulse.C.Types.UserStruct.struct_def@tok))
  :named fresh_token_Pulse.C.Types.UserStruct.struct_def@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x2))
     (and
      (is-Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1)
      (= @x2 (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x2)))
    :qid fuel_guarded_inversion_Pulse.C.Types.Struct.Aux.field_description_gen_t))
  :named fuel_guarded_inversion_Pulse.C.Types.Struct.Aux.field_description_gen_t))
; inversion axiom
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.C.Types.UserStruct.struct_def @u2 @x3))
     (and
      (is-Pulse.C.Types.UserStruct.Mkstruct_def @x1)
      (= @u2 (Pulse.C.Types.UserStruct.Mkstruct_def_@0 @x1))
      (= @x3 (Pulse.C.Types.UserStruct.Mkstruct_def_@t @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.C.Types.UserStruct.struct_def @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.C.Types.UserStruct.struct_def))
  :named fuel_guarded_inversion_Pulse.C.Types.UserStruct.struct_def))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9); use=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
       Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a))
     ;; def=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9); use=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT
         (ApplyTT Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok @x1)
         @x2)
        (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x1 @x2))
       :pattern
        ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x1 @x2))
       :qid
        function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type.1)))
    :pattern
     ((ApplyTT @x0 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok))
    :qid
     function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
  :named
   function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
; haseq for Tm_refine_06233b85c5209c206d8259740ab0bd1f
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,97-62,113); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u0 @x1 @x2))))
    :qid haseqTm_refine_06233b85c5209c206d8259740ab0bd1f))
  :named haseqTm_refine_06233b85c5209c206d8259740ab0bd1f))
; haseq for Tm_refine_0f0fa4ccde9797a926803bb87265fdf9
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(60,95-61,29); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0f0fa4ccde9797a926803bb87265fdf9))
  :named haseqTm_refine_0f0fa4ccde9797a926803bb87265fdf9))
; haseq for Tm_refine_144954efea9b39b9752756d122b4bec9
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50); use=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_144954efea9b39b9752756d122b4bec9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_144954efea9b39b9752756d122b4bec9 @x0))))
    :qid haseqTm_refine_144954efea9b39b9752756d122b4bec9))
  :named haseqTm_refine_144954efea9b39b9752756d122b4bec9))
; haseq for Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,64-62,92); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
  :named haseqTm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! (and
   (IsTotFun Pulse.C.Types.Struct.Aux.field_description_gen_t@tok)
   ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.eqtype)
      (HasType (Pulse.C.Types.Struct.Aux.field_description_gen_t @x0) (Tm_type (U_succ U_zero))))
     :pattern ((Pulse.C.Types.Struct.Aux.field_description_gen_t @x0))
     :qid kinding_Pulse.C.Types.Struct.Aux.field_description_gen_t@tok)))
  :named kinding_Pulse.C.Types.Struct.Aux.field_description_gen_t@tok))
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! (and
   ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.C.Types.UserStruct.struct_def@tok @u0))
     :pattern ((Pulse.C.Types.UserStruct.struct_def@tok @u0))
     :qid kinding_Pulse.C.Types.UserStruct.struct_def@tok))
   ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (Pulse.C.Types.UserStruct.struct_def @u0 @x1) (Tm_type (U_max (U_succ U_zero) @u0))))
     :pattern ((Pulse.C.Types.UserStruct.struct_def @u0 @x1))
     :qid kinding_Pulse.C.Types.UserStruct.struct_def@tok.1)))
  :named kinding_Pulse.C.Types.UserStruct.struct_def@tok))
; kinding_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-12,28); use=Pulse.C.Types.Struct.Aux.fsti(12,12-12,28)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero))))
    :qid kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
; kinding_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! (HasType Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_2fb55d2a5b8b6772e6603407d3c1219a))
; kinding_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,45-62,92); use=Pulse.C.Types.UserStruct.fsti(62,45-62,92)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8))
  :named kinding_Tm_arrow_37eba592f3f182c3bec3ef856b85f4d8))
; kinding_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c))
  :named kinding_Tm_arrow_5b78dff6aafaa5e0c6697486e306fe7c))
; kinding_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(60,21-61,29); use=Pulse.C.Types.UserStruct.fsti(60,21-61,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_783cbd66b06aec43077fc6f7d25603b7 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7))
  :named kinding_Tm_arrow_783cbd66b06aec43077fc6f7d25603b7))
; kinding_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-62,113); use=Pulse.C.Types.UserStruct.fsti(62,23-62,113)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa))
  :named kinding_Tm_arrow_7dbdb5ffaffa3375441a6fdabf0335fa))
; kinding_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(59,8-59,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f))
  :named kinding_Tm_arrow_93b42f6d3cf534fbaaa5176be961f12f))
; kinding_Tm_arrow_97a980d1bc43266c3e277b98466b5051
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(13,19-13,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_97a980d1bc43266c3e277b98466b5051 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_97a980d1bc43266c3e277b98466b5051))
  :named kinding_Tm_arrow_97a980d1bc43266c3e277b98466b5051))
; kinding_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec))
  :named kinding_Tm_arrow_a4e24499634ad7bc35b0169a0e7e0aec))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9); use=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x0 @x1)
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @x1))
    :pattern ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type))
  :named proj_equation_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(57,2-57,12); use=Pulse.C.Types.UserStruct.fsti(57,2-57,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2)
     (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
    :qid proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc))
  :named proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(56,2-56,8); use=Pulse.C.Types.UserStruct.fsti(56,2-56,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)
     (Pulse.C.Types.UserStruct.Mkstruct_def_@fields @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))
    :qid proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@fields))
  :named proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@fields))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_nonempty
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_nonempty))
  :named projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_nonempty))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type))
  :named projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef))
  :named projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t))
  :named projection_inverse_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@field_t))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@0
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @u0)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@0))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@extensionality
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x7)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@extensionality))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@extensionality))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x3)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@fields
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x2)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@fields))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@fields))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@get
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x5)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@get))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@get))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@get_mk
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x6)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@get_mk))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@get_mk))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@mk
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x4)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@mk))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@mk))
; Projection inverse
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.C.Types.UserStruct.Mkstruct_def_@t
      (Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
     @x1)
    :pattern ((Pulse.C.Types.UserStruct.Mkstruct_def @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@t))
  :named projection_inverse_Pulse.C.Types.UserStruct.Mkstruct_def_@t))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,97-62,113); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.UserStruct.fsti(62,97-62,102)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=Pulse.C.Types.UserStruct.fsti(62,103-62,113); use=Pulse.C.Types.UserStruct.fsti(62,97-62,102)
           (= @x3 @x4))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_06233b85c5209c206d8259740ab0bd1f.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_06233b85c5209c206d8259740ab0bd1f))
  :named refinement_interpretation_Tm_refine_06233b85c5209c206d8259740ab0bd1f))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(60,95-61,29); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.UserStruct.fsti(60,95-60,100)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=Pulse.C.Types.UserStruct.fsti(61,4-61,29); use=Pulse.C.Types.UserStruct.fsti(60,95-60,100)
           (= (ApplyTT (ApplyTT @x2 (ApplyTT @x3 @x4)) @x5) (ApplyTT @x4 @x5)))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_0f0fa4ccde9797a926803bb87265fdf9.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0f0fa4ccde9797a926803bb87265fdf9))
  :named refinement_interpretation_Tm_refine_0f0fa4ccde9797a926803bb87265fdf9))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50); use=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_144954efea9b39b9752756d122b4bec9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50); use=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50)
      (exists ((@x3 Term))
       (! (HasType @x3 @x2)
        :qid refinement_interpretation_Tm_refine_144954efea9b39b9752756d122b4bec9.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_144954efea9b39b9752756d122b4bec9 @x2)))
    :qid refinement_interpretation_Tm_refine_144954efea9b39b9752756d122b4bec9))
  :named refinement_interpretation_Tm_refine_144954efea9b39b9752756d122b4bec9))
; refinement_interpretation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,64-62,92); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.C.Types.UserStruct.fsti(62,64-62,69)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=Pulse.C.Types.UserStruct.fsti(62,70-62,92); use=Pulse.C.Types.UserStruct.fsti(62,64-62,69)
           (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x5) @x4)))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
  :named refinement_interpretation_Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,97-62,113); use=Pulse.C.Types.UserStruct.fsti(62,97-62,113)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_06233b85c5209c206d8259740ab0bd1f @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_06233b85c5209c206d8259740ab0bd1f))
  :named refinement_kinding_Tm_refine_06233b85c5209c206d8259740ab0bd1f))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(60,95-61,29); use=Pulse.C.Types.UserStruct.fsti(60,95-61,29)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0f0fa4ccde9797a926803bb87265fdf9 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0f0fa4ccde9797a926803bb87265fdf9))
  :named refinement_kinding_Tm_refine_0f0fa4ccde9797a926803bb87265fdf9))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50); use=Pulse.C.Types.Struct.Aux.fsti(11,22-11,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_144954efea9b39b9752756d122b4bec9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_144954efea9b39b9752756d122b4bec9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_144954efea9b39b9752756d122b4bec9))
  :named refinement_kinding_Tm_refine_144954efea9b39b9752756d122b4bec9))
; refinement kinding
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(62,64-62,92); use=Pulse.C.Types.UserStruct.fsti(62,64-62,92)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
  :named refinement_kinding_Tm_refine_cf6318d53e0ce32325110c3ecd7b1b8b))
; subterm ordering
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
      (Pulse.C.Types.Struct.Aux.field_description_gen_t @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t @x1 @x2 @x3 @x4)
       (Pulse.C.Types.Struct.Aux.field_description_gen_t @x5)))
    :qid subterm_ordering_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
  :named subterm_ordering_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t))
; subterm ordering
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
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
      (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Pulse.C.Types.UserStruct.struct_def @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.C.Types.UserStruct.Mkstruct_def @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Pulse.C.Types.UserStruct.struct_def @u1 @x9)))
    :qid subterm_ordering_Pulse.C.Types.UserStruct.Mkstruct_def))
  :named subterm_ordering_Pulse.C.Types.UserStruct.Mkstruct_def))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9); use=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT
      (ApplyTT Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok @x0)
      @x1)
     (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x0 @x1))
    :pattern
     ((ApplyTT
       (ApplyTT Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok @x0)
       @x1))
    :qid
     token_correspondence_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
  :named
   token_correspondence_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
; name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.field_description_gen_t; Namespace Pulse.C.Types.Struct.Aux; Name Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28); use=Pulse.C.Types.Struct.Aux.fsti(10,5-10,28)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Pulse.C.Types.Struct.Aux.field_description_gen_t@tok @x0)
     (Pulse.C.Types.Struct.Aux.field_description_gen_t @x0))
    :pattern ((ApplyTT Pulse.C.Types.Struct.Aux.field_description_gen_t@tok @x0))
    :pattern ((Pulse.C.Types.Struct.Aux.field_description_gen_t @x0))
    :qid token_correspondence_Pulse.C.Types.Struct.Aux.field_description_gen_t@tok))
  :named token_correspondence_Pulse.C.Types.Struct.Aux.field_description_gen_t@tok))
; name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_def; Namespace Pulse.C.Types.UserStruct; Name Pulse.C.Types.UserStruct.Mkstruct_def; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-55,15); use=Pulse.C.Types.UserStruct.fsti(55,5-55,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (Pulse.C.Types.UserStruct.struct_def@tok @u0) @x1)
     (Pulse.C.Types.UserStruct.struct_def @u0 @x1))
    :pattern ((ApplyTT (Pulse.C.Types.UserStruct.struct_def@tok @u0) @x1))
    :pattern ((Pulse.C.Types.UserStruct.struct_def @u0 @x1))
    :qid token_correspondence_Pulse.C.Types.UserStruct.struct_def@tok))
  :named token_correspondence_Pulse.C.Types.UserStruct.struct_def@tok))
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
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9); use=Pulse.C.Types.Struct.Aux.fsti(12,2-12,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x0)))
     (HasType
      (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x0 @x1)
      (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0)))
    :pattern ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type @x0 @x1))
    :qid typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
  :named typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(57,2-57,12); use=Pulse.C.Types.UserStruct.fsti(57,2-57,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1)))
     (HasType
      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2)
      (Pulse.C.Types.Struct.Aux.field_description_gen_t
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc))
  :named typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(56,2-56,8); use=Pulse.C.Types.UserStruct.fsti(56,2-56,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1)))
     (HasType
      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)
      (FStar.Set.set Prims.string)))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields))
  :named typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields))
(push) ;; push{1
; universe local constant
(declare-fun uu___508 () Universe)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: Type)
;   (sd: Pulse.C.Types.UserStruct.struct_def t)
;   (x: t)
;   (f: Pulse.C.Types.UserStruct.field_t sd.fields)
;   (v: sd.field_desc.fd_type f)
;   (f': Pulse.C.Types.UserStruct.field_t sd.fields).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (sd.field_desc.fd_type f')).
;     (forall (x: sd.field_desc.fd_type f'). {:pattern Prims.guard_free (k x)} k x) ==>
;     f = f' == true ==>
;     Prims.has_type v
;       ((match
;             sd.field_desc
;               as proj_ret returns$ _: Pulse.C.Types.UserStruct.field_t sd.fields -> Type0
;           with
;           | { fd_nonempty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) f')
; Context: While encoding a query
; While typechecking the top-level declaration ‘let set_aux’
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
       (HasType @x0 (Tm_type uu___508))
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def uu___508 @x0))
       (HasType @x2 @x0)
       (HasType
        @x3
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___508 @x0 @x1)))
       (HasType
        @x4
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___508 @x0 @x1)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc uu___508 @x0 @x1))
         @x3))
       (HasType
        @x5
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___508 @x0 @x1))))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Prims.pure_post
            U_zero
            (ApplyTT
             (ApplyTT
              (ApplyTT
               Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
               (Pulse.C.Types.UserStruct.field_t
                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___508 @x0 @x1)))
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc uu___508 @x0 @x1))
             @x5)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.C.Types.UserStruct.fsti(74,2-74,35)
          (forall ((@x7 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.UserStruct.fsti(74,2-74,35)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.UserStruct.fsti(74,2-74,35)
             (ApplyTT @x6 @x7))
            :pattern ((ApplyTT @x6 @x7))
            :qid @query.2))
          ;; def=Pulse.C.Types.UserStruct.fsti(74,5-74,11); use=Pulse.C.Types.UserStruct.fsti(74,5-74,11)
          (=
           (Prims.op_Equality
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___508 @x0 @x1))
            @x3
            @x5)
           (BoxBool true)))
         ;; def=Pulse.C.Types.UserStruct.fsti(72,63-72,64); use=Pulse.C.Types.UserStruct.fsti(74,17-74,18)
         (or
          label_1
          (HasType
           @x4
           (ApplyTT
            (let
              ((@lb7
                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc uu___508 @x0 @x1)))
             (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @lb7))
            @x5))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.set_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get (Universe Term Term) Term)
(declare-fun Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok (Universe) Term)
(declare-fun Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk (Universe Term Term) Term)
(declare-fun Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok (Universe) Term)
(declare-fun Pulse.C.Types.UserStruct.set (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.UserStruct.set_aux (Universe Term Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.UserStruct.set_aux@tok (Universe) Term)
; _: t -> f: field_t projectee.fields -> projectee.field_desc.fd_type f
(declare-fun Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c (Term Universe Term) Term)
; projectee: struct_def t -> _: t -> f: field_t projectee.fields -> projectee.field_desc.fd_type f
(declare-fun Tm_arrow_1e400f50333f0d32ed894c14799adba8 (Universe) Term)
; projectee: struct_def t -> _: (f: field_t projectee.fields -> projectee.field_desc.fd_type f) -> t
(declare-fun Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 (Universe) Term)
; f: field_t projectee.fields -> projectee.field_desc.fd_type f
(declare-fun Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 (Universe Term Term) Term)
; sd: struct_def t ->     x: t ->     f: field_t sd.fields ->     v: sd.field_desc.fd_type f ->     f': field_t sd.fields   -> sd.field_desc.fd_type f'
(declare-fun Tm_arrow_74fa91f7454df11b08990bc45d25ffcd (Universe) Term)
; _: (f: field_t projectee.fields -> projectee.field_desc.fd_type f) -> t
(declare-fun Tm_arrow_943f423b70c27466bcbcec7d34880adb (Universe Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
    :qid @kick_partial_app_41146106ada0d6e06f51a7cf80409124))
  :named @kick_partial_app_41146106ada0d6e06f51a7cf80409124))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok @u0) @x1) @x2) @x3)
        @x4)
       @x5)
      @x6))
    :pattern ((Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_73396949be63d3931b473e96fdf28d15))
  :named @kick_partial_app_73396949be63d3931b473e96fdf28d15))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid @kick_partial_app_d887da296654473064b051e244f688ab))
  :named @kick_partial_app_d887da296654473064b051e244f688ab))
; interpretation_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(55,17-59,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x1 @u2 @x3))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(55,17-59,62)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType
           @x5
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u2 @x1 @x3))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u2 @x1 @x3)))
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u2 @x1 @x3))
           @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(55,17-59,62)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x1 @u2 @x3)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c))
; interpretation_Tm_arrow_1e400f50333f0d32ed894c14799adba8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-59,62); use=Pulse.C.Types.UserStruct.fsti(55,5-59,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1e400f50333f0d32ed894c14799adba8 @u1))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,5-59,62); use=Pulse.C.Types.UserStruct.fsti(55,5-59,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_1e400f50333f0d32ed894c14799adba8.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(55,5-59,62); use=Pulse.C.Types.UserStruct.fsti(55,5-59,62)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_1e400f50333f0d32ed894c14799adba8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1e400f50333f0d32ed894c14799adba8 @u1)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_1e400f50333f0d32ed894c14799adba8))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_1e400f50333f0d32ed894c14799adba8))
; interpretation_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-58,56); use=Pulse.C.Types.UserStruct.fsti(55,5-58,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 @u1))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,5-58,56); use=Pulse.C.Types.UserStruct.fsti(55,5-58,56)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(55,5-58,56); use=Pulse.C.Types.UserStruct.fsti(55,5-58,56)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 @u1)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8))
; interpretation_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 @u1 @x2 @x3))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
         (HasType
          (ApplyTT @x0 @x4)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u1 @x2 @x3))
           @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 @u1 @x2 @x3)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443))
; interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_74fa91f7454df11b08990bc45d25ffcd @u1))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2))
          (HasType @x4 @x2)
          (HasType
           @x5
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
          (HasType
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u1 @x2 @x3))
            @x5))
          (HasType
           @x7
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u1 @x2 @x3))
           @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.2))
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.3))
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.4))
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2))
          (HasType @x4 @x2)
          (HasType
           @x5
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3))))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.5))
      ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.C.Types.UserStruct.struct_def @u1 @x2))
          (HasType @x4 @x2)
          (HasType
           @x5
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
          (HasType
           @x6
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u1 @x2 @x3)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u1 @x2 @x3))
            @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_74fa91f7454df11b08990bc45d25ffcd @u1)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd))
; interpretation_Tm_arrow_943f423b70c27466bcbcec7d34880adb
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(55,17-58,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u1 @x2 @x3))
     (and
      ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(55,17-58,56)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_943f423b70c27466bcbcec7d34880adb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u1 @x2 @x3)))
    :qid Pulse.C.Types.UserStruct_interpretation_Tm_arrow_943f423b70c27466bcbcec7d34880adb))
  :named Pulse.C.Types.UserStruct_interpretation_Tm_arrow_943f423b70c27466bcbcec7d34880adb))
; Equation for Pulse.C.Types.UserStruct.set
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(77,4-77,7); use=Pulse.C.Types.UserStruct.fsti(77,4-77,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0) @x1) @x2)
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok @u0) @x1) @x2) @x3)
        @x4)
       @x5)))
    :pattern ((Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.C.Types.UserStruct.set))
  :named equation_Pulse.C.Types.UserStruct.set))
; Equation for Pulse.C.Types.UserStruct.set_aux
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(71,4-71,11); use=Pulse.C.Types.UserStruct.fsti(71,4-71,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (let
       ((@lb7
         (Prims.op_Equality
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))
          @x4
          @x6)))
      (ite
       (= @lb7 (BoxBool true))
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1)
          @x2)
         @x3)
        @x6))))
    :pattern ((Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.C.Types.UserStruct.set_aux))
  :named equation_Pulse.C.Types.UserStruct.set_aux))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(59,2-59,5); use=Pulse.C.Types.UserStruct.fsti(59,2-59,5)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0)
     (Tm_arrow_1e400f50333f0d32ed894c14799adba8 @u0))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0))
    :qid function_token_typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
  :named function_token_typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,2-58,4); use=Pulse.C.Types.UserStruct.fsti(58,2-58,4)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0)
     (Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 @u0))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0))
    :qid function_token_typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
  :named function_token_typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
; function token typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(71,4-71,11); use=Pulse.C.Types.UserStruct.fsti(71,4-71,11)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.C.Types.UserStruct.set_aux@tok @u0)
     (Tm_arrow_74fa91f7454df11b08990bc45d25ffcd @u0))
    :pattern ((Pulse.C.Types.UserStruct.set_aux@tok @u0))
    :qid function_token_typing_Pulse.C.Types.UserStruct.set_aux))
  :named function_token_typing_Pulse.C.Types.UserStruct.set_aux))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; kinding_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-59,62); use=Pulse.C.Types.UserStruct.fsti(55,17-59,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c))
  :named kinding_Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c))
; kinding_Tm_arrow_1e400f50333f0d32ed894c14799adba8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-59,62); use=Pulse.C.Types.UserStruct.fsti(55,5-59,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1e400f50333f0d32ed894c14799adba8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_1e400f50333f0d32ed894c14799adba8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_1e400f50333f0d32ed894c14799adba8))
  :named kinding_Tm_arrow_1e400f50333f0d32ed894c14799adba8))
; kinding_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,5-58,56); use=Pulse.C.Types.UserStruct.fsti(55,5-58,56)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8))
  :named kinding_Tm_arrow_56ce4bc0aa3fa5f8c0c341a408eecaa8))
; kinding_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,11-58,56); use=Pulse.C.Types.UserStruct.fsti(58,11-58,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443))
  :named kinding_Tm_arrow_6b6201ae7a8cdc043175e134a6d9d443))
; kinding_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(72,4-73,32); use=Pulse.C.Types.UserStruct.fsti(72,7-73,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_74fa91f7454df11b08990bc45d25ffcd @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_74fa91f7454df11b08990bc45d25ffcd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd))
  :named kinding_Tm_arrow_74fa91f7454df11b08990bc45d25ffcd))
; kinding_Tm_arrow_943f423b70c27466bcbcec7d34880adb
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(55,17-58,56); use=Pulse.C.Types.UserStruct.fsti(55,17-58,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_943f423b70c27466bcbcec7d34880adb))
  :named kinding_Tm_arrow_943f423b70c27466bcbcec7d34880adb))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(59,2-59,5); use=Pulse.C.Types.UserStruct.fsti(59,2-59,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
     (Pulse.C.Types.UserStruct.Mkstruct_def_@get @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@get))
  :named proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@get))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,2-58,4); use=Pulse.C.Types.UserStruct.fsti(58,2-58,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2)
     (Pulse.C.Types.UserStruct.Mkstruct_def_@mk @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
    :qid proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@mk))
  :named proj_equation_Pulse.C.Types.UserStruct.Mkstruct_def_@mk))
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
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(59,2-59,5); use=Pulse.C.Types.UserStruct.fsti(59,2-59,5)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.C.Types.UserStruct.fsti(59,2-59,5); use=Pulse.C.Types.UserStruct.fsti(59,2-59,5)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1) @x2)
       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
      :pattern
       ((ApplyTT
         (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1)
         @x2))
      :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
      :qid token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get.1))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0))
    :qid token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
  :named token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,2-58,4); use=Pulse.C.Types.UserStruct.fsti(58,2-58,4)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.C.Types.UserStruct.fsti(58,2-58,4); use=Pulse.C.Types.UserStruct.fsti(58,2-58,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0) @x1) @x2)
       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0) @x1) @x2))
      :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
      :qid token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk.1))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0))
    :qid token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
  :named token_correspondence_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(71,4-71,11); use=Pulse.C.Types.UserStruct.fsti(71,4-71,11)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.C.Types.UserStruct.fsti(71,4-71,11); use=Pulse.C.Types.UserStruct.fsti(71,4-71,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok @u0) @x1) @x2) @x3)
          @x4)
         @x5)
        @x6)
       (Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok @u0) @x1) @x2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_Pulse.C.Types.UserStruct.set_aux.1))
    :pattern ((Pulse.C.Types.UserStruct.set_aux@tok @u0))
    :qid token_correspondence_Pulse.C.Types.UserStruct.set_aux))
  :named token_correspondence_Pulse.C.Types.UserStruct.set_aux))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(59,2-59,5); use=Pulse.C.Types.UserStruct.fsti(59,2-59,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1)))
     (HasType
      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
      (Tm_arrow_174a20bfe92d05c0cff9542dd9b75e6c @x1 @u0 @x2)))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
  :named typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(58,2-58,4); use=Pulse.C.Types.UserStruct.fsti(58,2-58,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1)))
     (HasType
      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2)
      (Tm_arrow_943f423b70c27466bcbcec7d34880adb @u0 @x1 @x2)))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
    :qid typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
  :named typing_Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(77,4-77,7); use=Pulse.C.Types.UserStruct.fsti(77,4-77,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1))
      (HasType @x3 @x1)
      (HasType
       @x4
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
        @x4)))
     (HasType (Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5) @x1))
    :pattern ((Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.C.Types.UserStruct.set))
  :named typing_Pulse.C.Types.UserStruct.set))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.set_aux; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(71,4-71,11); use=Pulse.C.Types.UserStruct.fsti(71,4-71,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1))
      (HasType @x3 @x1)
      (HasType
       @x4
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
        @x4))
      (HasType
       @x6
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))))
     (HasType
      (Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (ApplyTT
       (ApplyTT
        (ApplyTT
         Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
         (Pulse.C.Types.UserStruct.field_t
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
       @x6)))
    :pattern ((Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.C.Types.UserStruct.set_aux))
  :named typing_Pulse.C.Types.UserStruct.set_aux))
(push) ;; push{1
; universe local constant
(declare-fun uu___1024 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok @u0) @x1) @x2) @x3)
        @x4)
       @x5)
      @x6))
    :pattern ((Pulse.C.Types.UserStruct.set_aux @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_fe64c0a9dccebe14581228919cb4d3ee))
  :named @kick_partial_app_fe64c0a9dccebe14581228919cb4d3ee))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk @u0 @x1 @x2))
    :qid @kick_partial_app_1cafa7db5bad488e5509319a439c9f2b))
  :named @kick_partial_app_1cafa7db5bad488e5509319a439c9f2b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid @kick_partial_app_3a21c495bfe7d4d9a13723c5581dfb0e))
  :named @kick_partial_app_3a21c495bfe7d4d9a13723c5581dfb0e))


; Encoding query formula : forall (t: Type)
;   (sd: Pulse.C.Types.UserStruct.struct_def t)
;   (x: t)
;   (f: Pulse.C.Types.UserStruct.field_t sd.fields)
;   (v: sd.field_desc.fd_type f)
;   (f': Pulse.C.Types.UserStruct.field_t sd.fields).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post (sd.field_desc.fd_type f')).
;         (forall (x: sd.field_desc.fd_type f'). {:pattern Prims.guard_free (k x)} k x) ==>
;         f = f' == true ==>
;         Prims.has_type v
;           ((match
;                 sd.field_desc
;                   as proj_ret returns$ _: Pulse.C.Types.UserStruct.field_t sd.fields -> Type0
;               with
;               | { fd_nonempty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) f')) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           sd.get (Pulse.C.Types.UserStruct.set sd x f v) f' ==
;           (match f = f' with
;             | true -> v
;             | _ -> sd.get x f') ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           sd.get (sd.mk (Pulse.C.Types.UserStruct.set_aux sd x f v)) f' ==
;           Pulse.C.Types.UserStruct.set_aux sd x f v f' ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get_set’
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
       (HasType @x0 (Tm_type uu___1024))
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def uu___1024 @x0))
       (HasType @x2 @x0)
       (HasType
        @x3
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___1024 @x0 @x1)))
       (HasType
        @x4
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___1024 @x0 @x1)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc uu___1024 @x0 @x1))
         @x3))
       (HasType
        @x5
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___1024 @x0 @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.C.Types.UserStruct.fsti(83,2-83,33); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Pulse.C.Types.UserStruct.fsti(83,2-83,33); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType
               @x7
               (Prims.pure_post
                U_zero
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                   (Pulse.C.Types.UserStruct.field_t
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___1024 @x0 @x1)))
                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc uu___1024 @x0 @x1))
                 @x5)))
              ;; def=Prims.fst(368,29-368,90); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
              (forall ((@x8 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
                 (ApplyTT @x7 @x8))
                :pattern ((ApplyTT @x7 @x8))
                :qid @query.3))
              ;; def=Pulse.C.Types.UserStruct.fsti(81,35-81,41); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
              (=
               (Prims.op_Equality
                (Pulse.C.Types.UserStruct.field_t
                 (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields uu___1024 @x0 @x1))
                @x3
                @x5)
               (BoxBool true)))
             ;; def=Pulse.C.Types.UserStruct.fsti(80,73-80,74); use=Pulse.C.Types.UserStruct.fsti(81,47-81,48)
             (or
              label_1
              (HasType
               @x4
               (ApplyTT
                (let
                  ((@lb8
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                     uu___1024
                     @x0
                     @x1)))
                 (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @lb8))
                @x5))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_2 (HasType @x7 Prims.unit))
               ;; def=Pulse.C.Types.UserStruct.fsti(81,2-81,67); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
               (or
                label_3
                ;; def=Pulse.C.Types.UserStruct.fsti(81,2-81,67); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok uu___1024)
                     @x0)
                    @x1)
                   (Pulse.C.Types.UserStruct.set uu___1024 @x0 @x1 @x2 @x3 @x4))
                  @x5)
                 (let
                   ((@lb8
                     (Prims.op_Equality
                      (Pulse.C.Types.UserStruct.field_t
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                        uu___1024
                        @x0
                        @x1))
                      @x3
                      @x5)))
                  (ite
                   (= @lb8 (BoxBool true))
                   @x4
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok uu___1024)
                       @x0)
                      @x1)
                     @x2)
                    @x5))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
                (ApplyTT @x6 @x7)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.unit)
              ;; def=Pulse.C.Types.UserStruct.fsti(61,4-61,29); use=Pulse.C.Types.UserStruct.fsti(83,5-83,11)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok uu___1024)
                   @x0)
                  @x1)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__mk@tok uu___1024)
                    @x0)
                   @x1)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.set_aux@tok uu___1024) @x0) @x1)
                     @x2)
                    @x3)
                   @x4)))
                @x5)
               (Pulse.C.Types.UserStruct.set_aux uu___1024 @x0 @x1 @x2 @x3 @x4 @x5)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.C.Types.UserStruct.fsti(83,2-83,33)
              (ApplyTT @x6 @x7)))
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

; QUERY ID: (Pulse.C.Types.UserStruct.get_set, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Pervasives.coerce_eq (Universe Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.fractionable (Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.null (Term Term) Term)
(declare-fun Pulse.C.Types.Base.null_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.ptr (Term Term) Term)
(declare-fun Pulse.C.Types.Base.ptr_gen (Universe Term) Term)
(declare-fun Pulse.C.Types.Base.pts_to (Term Term Term Term) Term)
(declare-fun Pulse.C.Types.Base.ref (Term Term) Term)
(declare-fun Pulse.C.Types.Base.unknown (Term Term) Term)
(declare-fun
 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef
 (Term Term)
 Term)
(declare-fun
 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
 ()
 Term)
(declare-fun Pulse.C.Types.UserStruct.has_struct_field (Term Term Term Term Term) Term)
(declare-fun Pulse.C.Types.UserStruct.struct_typedef (Term Term) Term)
; projectee: field_description_gen_t field_t -> s: field_t   -> Pulse.C.Types.Base.typedef (projectee.fd_type s)
(declare-fun Tm_arrow_289985195b3a6dee526480647098bc4d () Term)
; s: field_t -> Pulse.C.Types.Base.typedef (projectee.fd_type s)
(declare-fun Tm_arrow_36f44acf05bbb6f47662e92540b3e03b (Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
(declare-fun Tm_refine_f507d7736cb5cac1eb16032a71f8287a (Term Term) Term)
(declare-fun Tm_refine_ffc00121b6541d95c2aa627eb583ffd5 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.get_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid @kick_partial_app_05e106a7037f912b5c360c8cf8192362))
  :named @kick_partial_app_05e106a7037f912b5c360c8cf8192362))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.ghost_struct_field_focus; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1) @x2))
    :pattern ((Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get @u0 @x1 @x2))
    :qid @kick_partial_app_37d0f66ef85f0b10a52183063e81016b))
  :named @kick_partial_app_37d0f66ef85f0b10a52183063e81016b))
; kick_partial_app
;;; Fact-ids: Name Pulse.C.Types.UserStruct.has_struct_field; Namespace Pulse.C.Types.UserStruct
(assert
 (! (Valid
   (ApplyTT
    __uu__PartialApp
    Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok))
  :named @kick_partial_app_8e9a97162a250c6697eada12e3e8d084))
; interpretation_Tm_arrow_289985195b3a6dee526480647098bc4d
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_289985195b3a6dee526480647098bc4d)
     (and
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_289985195b3a6dee526480647098bc4d.1))
      (IsTotFun @x0)
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,5-13,56)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_289985195b3a6dee526480647098bc4d.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_289985195b3a6dee526480647098bc4d))
    :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_289985195b3a6dee526480647098bc4d))
  :named Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_289985195b3a6dee526480647098bc4d))
; interpretation_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x1 @x2))
     (and
      ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         (HasType
          (ApplyTT @x0 @x3)
          (Pulse.C.Types.Base.typedef
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
              @x1)
             @x2)
            @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x1 @x2)))
    :qid Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b))
  :named Pulse.C.Types.Struct.Aux_interpretation_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for FStar.Pervasives.coerce_eq
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,4-645,13); use=FStar.Pervasives.fsti(645,4-645,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.coerce_eq))
  :named equation_FStar.Pervasives.coerce_eq))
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
; function token typing
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12); use=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
       Tm_arrow_289985195b3a6dee526480647098bc4d))
     ;; def=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12); use=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
          @x1)
         @x2)
        (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x1 @x2))
       :pattern
        ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x1 @x2))
       :qid
        function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef.1)))
    :pattern
     ((ApplyTT @x0 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok))
    :qid
     function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
  :named
   function_token_typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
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
; kinding_Tm_arrow_289985195b3a6dee526480647098bc4d
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! (HasType Tm_arrow_289985195b3a6dee526480647098bc4d (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_289985195b3a6dee526480647098bc4d))
; kinding_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56); use=Pulse.C.Types.Struct.Aux.fsti(10,30-13,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b))
  :named kinding_Tm_arrow_36f44acf05bbb6f47662e92540b3e03b))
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
; Lemma: Pulse.C.Types.UserStruct.get_set
;;; Fact-ids: Name Pulse.C.Types.UserStruct.get_set; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.C.Types.UserStruct.struct_def @u0 @x1))
      (HasType @x3 @x1)
      (HasType
       @x4
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
      (HasType
       @x5
       (ApplyTT
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2)))
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc @u0 @x1 @x2))
        @x4))
      (HasType
       @x6
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))))
     ;; def=Pulse.C.Types.UserStruct.fsti(81,2-81,67); use=Pulse.C.Types.UserStruct.fsti(81,2-81,67)
     (=
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1)
         @x2)
        (Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5))
       @x6)
      (let
        ((@lb7
          (Prims.op_Equality
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields @u0 @x1 @x2))
           @x4
           @x6)))
       (ite
        (= @lb7 (BoxBool true))
        @x5
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1)
           @x2)
          @x3)
         @x6)))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok @u0) @x1)
         @x2)
        (Pulse.C.Types.UserStruct.set @u0 @x1 @x2 @x3 @x4 @x5))
       @x6))
    :qid lemma_Pulse.C.Types.UserStruct.get_set))
  :named lemma_Pulse.C.Types.UserStruct.get_set))
; Projector equation
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12); use=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x0 @x1)
     (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef @x1))
    :pattern
     ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x0 @x1))
    :qid proj_equation_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef))
  :named proj_equation_Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_typedef))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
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
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12); use=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT
      (ApplyTT Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok @x0)
      @x1)
     (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x0 @x1))
    :pattern
     ((ApplyTT
       (ApplyTT Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok @x0)
       @x1))
    :qid
     token_correspondence_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
  :named
   token_correspondence_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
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
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,4-645,13); use=FStar.Pervasives.fsti(645,4-645,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.coerce_eq @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.coerce_eq))
  :named typing_FStar.Pervasives.coerce_eq))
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
;;; Fact-ids: Name Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef; Namespace Pulse.C.Types.Struct.Aux
(assert
 (! ;; def=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12); use=Pulse.C.Types.Struct.Aux.fsti(13,2-13,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (Pulse.C.Types.Struct.Aux.field_description_gen_t @x0)))
     (HasType
      (Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x0 @x1)
      (Tm_arrow_36f44acf05bbb6f47662e92540b3e03b @x0 @x1)))
    :pattern
     ((Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef @x0 @x1))
    :qid typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
  :named typing_Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.has_struct_field; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(91,4-91,20); use=Pulse.C.Types.UserStruct.fsti(91,4-91,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
      (HasType @x2 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)))
      (HasType
       @x3
       (Pulse.C.Types.UserStruct.field_t
        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
      (HasType
       @x4
       (Pulse.C.Types.Base.ref
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
         @x3)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
         @x3))))
     (HasType (Pulse.C.Types.UserStruct.has_struct_field @x0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.C.Types.UserStruct.has_struct_field @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.C.Types.UserStruct.has_struct_field))
  :named typing_Pulse.C.Types.UserStruct.has_struct_field))
; free var typing
;;; Fact-ids: Name Pulse.C.Types.UserStruct.struct_typedef; Namespace Pulse.C.Types.UserStruct
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(86,4-86,18); use=Pulse.C.Types.UserStruct.fsti(86,4-86,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0)))
     (HasType (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1) (Pulse.C.Types.Base.typedef @x0)))
    :pattern ((Pulse.C.Types.UserStruct.struct_typedef @x0 @x1))
    :qid typing_Pulse.C.Types.UserStruct.struct_typedef))
  :named typing_Pulse.C.Types.UserStruct.struct_typedef))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(175,2-178,4); use=Pulse.C.Types.UserStruct.fsti(175,2-178,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2))
  :named refinement_kinding_Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(175,2-178,4); use=Pulse.C.Types.UserStruct.fsti(175,2-178,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.C.Types.Base.typedef @x2))
      ;; def=Pulse.C.Types.UserStruct.fsti(176,4-176,38); use=Pulse.C.Types.UserStruct.fsti(176,4-176,38)
      (=
       @x2
       (ApplyTT
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x3 @x4)))
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x3 @x4))
        @x5))
      ;; def=Pulse.C.Types.UserStruct.fsti(177,4-177,41); use=Pulse.C.Types.UserStruct.fsti(177,4-177,41)
      (=
       @x1
       (ApplyTT
        (ApplyTT
         (ApplyTT
          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x3 @x4)))
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x3 @x4))
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2))
  :named refinement_interpretation_Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2))
; haseq for Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(175,2-178,4); use=Pulse.C.Types.UserStruct.fsti(175,2-178,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (Pulse.C.Types.Base.typedef @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d8f942aff778c7b9d788f2e4dc7158a2))
  :named haseqTm_refine_d8f942aff778c7b9d788f2e4dc7158a2))





















; Encoding query formula : (forall (t: Type0)
;     (t': Type0)
;     (sd: Pulse.C.Types.UserStruct.struct_def t)
;     (v: FStar.Ghost.erased t)
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.UserStruct.struct_typedef sd))
;     (field: Pulse.C.Types.UserStruct.field_t sd.fields).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (td': Pulse.C.Types.Base.typedef t').
;       t' == sd.field_desc.fd_type field ==> sd.field_desc.fd_type field == t') /\
; (forall (t: Type0)
;     (t': Type0)
;     (sd: Pulse.C.Types.UserStruct.struct_def t)
;     (v: FStar.Ghost.erased t)
;     (r: Pulse.C.Types.Base.ref (Pulse.C.Types.UserStruct.struct_typedef sd))
;     (field: Pulse.C.Types.UserStruct.field_t sd.fields)
;     (td':
;     Pulse.C.Types.Base.typedef t'
;       {t' == sd.field_desc.fd_type field /\ td' == sd.field_desc.fd_typedef field})
;     (r': Pulse.C.Types.Base.ref td').
;     (* - Could not prove post-condition *)
;     Pulse.C.Types.Base.ref td' == Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field) /\
;     (forall (any_result: Prims.unit)
;         (any_result: Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field)).
;         FStar.Pervasives.coerce_eq () r' == any_result ==>
;         (forall (any_result: Pulse.Lib.Core.slprop).
;             Pulse.C.Types.UserStruct.has_struct_field r field (FStar.Pervasives.coerce_eq () r') ==
;             any_result ==>
;             (forall (any_result: t).
;                 v == any_result ==>
;                 (forall (ghost_result: sd.field_desc.fd_type field).
;                     Pulse.C.Types.Base.fractionable (sd.field_desc.fd_typedef field) ghost_result ==>
;                     Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field) == ghost_result ==>
;                     (forall (any_result: t).
;                         Pulse.C.Types.UserStruct.set sd
;                           v
;                           field
;                           (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)) ==
;                         any_result ==>
;                         (forall (any_result: FStar.Ghost.erased t).
;                             Pulse.C.Types.UserStruct.set sd
;                               v
;                               field
;                               (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)) ==
;                             any_result ==>
;                             (forall (any_result: Pulse.Lib.Core.slprop).
;                                 Pulse.C.Types.Base.pts_to r
;                                   (Pulse.C.Types.UserStruct.set sd
;                                       v
;                                       field
;                                       (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field))) ==
;                                 any_result ==>
;                                 Pulse.C.Types.Base.ref td' ==
;                                 Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.UserStruct.struct_field0’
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
   ;; def=Pulse.C.Types.UserStruct.fsti(168,0-181,242); use=Pulse.C.Types.UserStruct.fsti(168,0-181,242)
   (and
    ;; def=Pulse.C.Types.UserStruct.fsti(168,0-181,242); use=Pulse.C.Types.UserStruct.fsti(168,0-181,242)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type U_zero))
        (HasType @x1 (Tm_type U_zero))
        (HasType @x2 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
        (HasType @x3 (FStar.Ghost.erased U_zero @x0))
        (HasType @x4 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x2)))
        (HasType
         @x5
         (Pulse.C.Types.UserStruct.field_t
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2))))
       ;; def=Pulse.C.Types.UserStruct.fsti(169,7-181,242); use=Pulse.C.Types.UserStruct.fsti(169,7-181,242)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Pulse.C.Types.Base.typedef @x1))
           ;; def=Pulse.C.Types.UserStruct.fsti(176,4-176,38); use=Pulse.C.Types.UserStruct.fsti(176,4-176,38)
           (=
            @x1
            (ApplyTT
             (ApplyTT
              (ApplyTT
               Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
               (Pulse.C.Types.UserStruct.field_t
                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
             @x5)))
          ;; def=Pulse.C.Types.UserStruct.fsti(170,3-170,5); use=Pulse.C.Types.UserStruct.fsti(177,11-177,41)
          (or
           label_1
           ;; def=Pulse.C.Types.UserStruct.fsti(170,3-170,5); use=Pulse.C.Types.UserStruct.fsti(177,11-177,41)
           (=
            (ApplyTT
             (ApplyTT
              (ApplyTT
               Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
               (Pulse.C.Types.UserStruct.field_t
                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
             @x5)
            @x1)))
         :qid @query.1)))
      :qid @query))
    ;; def=Pulse.C.Types.UserStruct.fsti(168,0-181,242); use=Pulse.C.Types.UserStruct.fsti(168,0-181,242)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type U_zero))
        (HasType @x1 (Tm_type U_zero))
        (HasType @x2 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
        (HasType @x3 (FStar.Ghost.erased U_zero @x0))
        (HasType @x4 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x2)))
        (HasType
         @x5
         (Pulse.C.Types.UserStruct.field_t
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
        (HasType @x6 (Tm_refine_d8f942aff778c7b9d788f2e4dc7158a2 @x1 @x0 @x2 @x5))
        (HasType @x7 (Pulse.C.Types.Base.ref @x1 @x6)))
       ;; def=Prims.fst(427,77-427,89); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
       (and
        ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.UserStruct.fsti(181,51-181,53)
        (or
         label_2
         ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.UserStruct.fsti(181,51-181,53)
         (=
          (Pulse.C.Types.Base.ref @x1 @x6)
          (Pulse.C.Types.Base.ref
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
            @x5)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
            @x5))))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
        (forall ((@x8 Term))
         (! (implies
           (HasType @x8 Prims.unit)
           ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
           (forall ((@x9 Term))
            (! (implies
              (and
               (HasType
                @x9
                (Pulse.C.Types.Base.ref
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                    (Pulse.C.Types.UserStruct.field_t
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
                  @x5)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                    (Pulse.C.Types.UserStruct.field_t
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
                  @x5)))
               ;; def=Pulse.C.Types.UserStruct.fsti(96,3-181,57); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
               (=
                (FStar.Pervasives.coerce_eq
                 U_zero
                 (Pulse.C.Types.Base.ref @x1 @x6)
                 (Pulse.C.Types.Base.ref
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                     (Pulse.C.Types.UserStruct.field_t
                      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
                   @x5)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                     (Pulse.C.Types.UserStruct.field_t
                      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x2)))
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x2))
                   @x5))
                 Tm_unit
                 @x7)
                @x9))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
              (forall ((@x10 Term))
               (! (implies
                 (and
                  (HasType @x10 Pulse.Lib.Core.slprop)
                  ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                  (=
                   (Pulse.C.Types.UserStruct.has_struct_field
                    @x0
                    @x2
                    @x4
                    @x5
                    (FStar.Pervasives.coerce_eq
                     U_zero
                     (Pulse.C.Types.Base.ref @x1 @x6)
                     (Pulse.C.Types.Base.ref
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                         (Pulse.C.Types.UserStruct.field_t
                          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                           U_zero
                           @x0
                           @x2)))
                        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                         U_zero
                         @x0
                         @x2))
                       @x5)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                         (Pulse.C.Types.UserStruct.field_t
                          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                           U_zero
                           @x0
                           @x2)))
                        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                         U_zero
                         @x0
                         @x2))
                       @x5))
                     Tm_unit
                     @x7))
                   @x10))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                 (forall ((@x11 Term))
                  (! (implies
                    (and
                     (HasType @x11 @x0)
                     ;; def=Pulse.C.Types.UserStruct.fsti(77,39-181,94); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                     (= (FStar.Ghost.reveal U_zero @x0 @x3) @x11))
                    ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.UserStruct.fsti(181,102-181,109)
                    (forall ((@x12 Term))
                     (! (implies
                       (and
                        (HasType
                         @x12
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                            (Pulse.C.Types.UserStruct.field_t
                             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                              U_zero
                              @x0
                              @x2)))
                           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                            U_zero
                            @x0
                            @x2))
                          @x5))
                        ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.UserStruct.fsti(181,102-181,109)
                        (Valid
                         ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.UserStruct.fsti(181,102-181,109)
                         (Pulse.C.Types.Base.fractionable
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                             (Pulse.C.Types.UserStruct.field_t
                              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                               U_zero
                               @x0
                               @x2)))
                            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                             U_zero
                             @x0
                             @x2))
                           @x5)
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                             (Pulse.C.Types.UserStruct.field_t
                              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                               U_zero
                               @x0
                               @x2)))
                            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                             U_zero
                             @x0
                             @x2))
                           @x5)
                          @x12))
                        ;; def=Pulse.C.Types.UserStruct.fsti(77,69-181,143); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                        (=
                         (Pulse.C.Types.Base.unknown
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                             (Pulse.C.Types.UserStruct.field_t
                              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                               U_zero
                               @x0
                               @x2)))
                            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                             U_zero
                             @x0
                             @x2))
                           @x5)
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                             (Pulse.C.Types.UserStruct.field_t
                              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                               U_zero
                               @x0
                               @x2)))
                            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                             U_zero
                             @x0
                             @x2))
                           @x5))
                         @x12))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType @x13 @x0)
                           ;; def=Pulse.C.Types.UserStruct.fsti(181,15-181,241); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                           (=
                            (Pulse.C.Types.UserStruct.set
                             U_zero
                             @x0
                             @x2
                             (FStar.Ghost.reveal U_zero @x0 @x3)
                             @x5
                             (Pulse.C.Types.Base.unknown
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                 (Pulse.C.Types.UserStruct.field_t
                                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                   U_zero
                                   @x0
                                   @x2)))
                                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                 U_zero
                                 @x0
                                 @x2))
                               @x5)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                                 (Pulse.C.Types.UserStruct.field_t
                                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                   U_zero
                                   @x0
                                   @x2)))
                                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                 U_zero
                                 @x0
                                 @x2))
                               @x5)))
                            @x13))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 (FStar.Ghost.erased U_zero @x0))
                              ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                              (=
                               (FStar.Ghost.hide
                                U_zero
                                @x0
                                (Pulse.C.Types.UserStruct.set
                                 U_zero
                                 @x0
                                 @x2
                                 (FStar.Ghost.reveal U_zero @x0 @x3)
                                 @x5
                                 (Pulse.C.Types.Base.unknown
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                     (Pulse.C.Types.UserStruct.field_t
                                      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                       U_zero
                                       @x0
                                       @x2)))
                                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                     U_zero
                                     @x0
                                     @x2))
                                   @x5)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                                     (Pulse.C.Types.UserStruct.field_t
                                      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                       U_zero
                                       @x0
                                       @x2)))
                                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                     U_zero
                                     @x0
                                     @x2))
                                   @x5))))
                               @x14))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                             (forall ((@x15 Term))
                              (! (implies
                                (and
                                 (HasType @x15 Pulse.Lib.Core.slprop)
                                 ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.UserStruct.fsti(181,15-181,241)
                                 (=
                                  (Pulse.C.Types.Base.pts_to
                                   @x0
                                   (Pulse.C.Types.UserStruct.struct_typedef @x0 @x2)
                                   @x4
                                   (FStar.Ghost.hide
                                    U_zero
                                    @x0
                                    (Pulse.C.Types.UserStruct.set
                                     U_zero
                                     @x0
                                     @x2
                                     (FStar.Ghost.reveal U_zero @x0 @x3)
                                     @x5
                                     (Pulse.C.Types.Base.unknown
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                         (Pulse.C.Types.UserStruct.field_t
                                          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                           U_zero
                                           @x0
                                           @x2)))
                                        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                         U_zero
                                         @x0
                                         @x2))
                                       @x5)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                                         (Pulse.C.Types.UserStruct.field_t
                                          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                           U_zero
                                           @x0
                                           @x2)))
                                        (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                         U_zero
                                         @x0
                                         @x2))
                                       @x5)))))
                                  @x15))
                                ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.UserStruct.fsti(181,203-181,205)
                                (or
                                 label_3
                                 ;; def=FStar.Pervasives.fsti(645,44-645,52); use=Pulse.C.Types.UserStruct.fsti(181,203-181,205)
                                 (=
                                  (Pulse.C.Types.Base.ref @x1 @x6)
                                  (Pulse.C.Types.Base.ref
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                      (Pulse.C.Types.UserStruct.field_t
                                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                        U_zero
                                        @x0
                                        @x2)))
                                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                      U_zero
                                      @x0
                                      @x2))
                                    @x5)
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                                      (Pulse.C.Types.UserStruct.field_t
                                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                        U_zero
                                        @x0
                                        @x2)))
                                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                      U_zero
                                      @x0
                                      @x2))
                                    @x5)))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.struct_field0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
















; Encoding query formula : forall (t: Type0)
;   (sd: Pulse.C.Types.UserStruct.struct_def t)
;   (v: FStar.Ghost.erased t)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.UserStruct.struct_typedef sd))
;   (field: Pulse.C.Types.UserStruct.field_t sd.fields).
;   (forall (r': Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field)).
;       (* - Could not prove post-condition *)
;       forall (any_result: t).
;         v == any_result ==>
;         (forall (ghost_result: sd.field_desc.fd_type field).
;             Pulse.C.Types.Base.fractionable (sd.field_desc.fd_typedef field) ghost_result ==>
;             Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field) == ghost_result ==>
;             (forall (any_result: t).
;                 Pulse.C.Types.UserStruct.set sd
;                   v
;                   field
;                   (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)) ==
;                 any_result ==>
;                 (forall (any_result: FStar.Ghost.erased t).
;                     Pulse.C.Types.UserStruct.set sd
;                       v
;                       field
;                       (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)) ==
;                     any_result ==>
;                     (forall (any_result: Pulse.Lib.Core.slprop).
;                         Pulse.C.Types.Base.pts_to r
;                           (Pulse.C.Types.UserStruct.set sd
;                               v
;                               field
;                               (Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field))) ==
;                         any_result ==>
;                         (forall (any_result: sd.field_desc.fd_type field).
;                             sd.get v field == any_result ==>
;                             Prims.has_type (sd.get v field)
;                               ((match
;                                     match
;                                       sd
;                                         as proj_ret
;                                           returns$
;                                             Pulse.C.Types.Struct.Aux.field_description_gen_t (Pulse.C.Types.UserStruct.field_t
;                                                   (match
;                                                       proj_ret
;                                                         as proj_ret
;                                                           returns$ FStar.Set.set Prims.string
;                                                     with
;                                                     | { fields = fields ;
;                                                       field_desc = _ ;
;                                                       mk = _ ;
;                                                       get = _ ;
;                                                       get_mk = _ ;
;                                                       extensionality = _ } ->
;                                                       fields))
;                                     with
;                                     | { fields = _ ;
;                                       field_desc = field_desc ;
;                                       mk = _ ;
;                                       get = _ ;
;                                       get_mk = _ ;
;                                       extensionality = _ } ->
;                                       field_desc
;                                       as proj_ret
;                                         returns$
; 
;                                               _:
;                                                 Pulse.C.Types.UserStruct.field_t (match
;                                                       sd
;                                                         as proj_ret
;                                                           returns$ FStar.Set.set Prims.string
;                                                     with
;                                                     | { fields = fields ;
;                                                       field_desc = _ ;
;                                                       mk = _ ;
;                                                       get = _ ;
;                                                       get_mk = _ ;
;                                                       extensionality = _ } ->
;                                                       fields)
;                                             -> Type0
;                                   with
;                                   | { fd_nonempty = _ ; fd_type = fd_type ; fd_typedef = _ } ->
;                                     fd_type) field))))))) /\
;   (match
;       match
;         sd
;           as proj_ret
;             returns$
;               Pulse.C.Types.Struct.Aux.field_description_gen_t (Pulse.C.Types.UserStruct.field_t (match
;                         proj_ret as proj_ret returns$ FStar.Set.set Prims.string
;                       with
;                       | { fields = fields ;
;                         field_desc = _ ;
;                         mk = _ ;
;                         get = _ ;
;                         get_mk = _ ;
;                         extensionality = _ } ->
;                         fields))
;       with
;       | { fields = _ ; field_desc = field_desc ; mk = _ ; get = _ ; get_mk = _ ; extensionality = _
;       } ->
;         field_desc
;         as proj_ret
;           returns$
; 
;                 _:
;                   Pulse.C.Types.UserStruct.field_t (match
;                         sd as proj_ret returns$ FStar.Set.set Prims.string
;                       with
;                       | { fields = fields ;
;                         field_desc = _ ;
;                         mk = _ ;
;                         get = _ ;
;                         get_mk = _ ;
;                         extensionality = _ } ->
;                         fields)
;               -> Type0
;     with
;     | { fd_nonempty = _ ; fd_type = fd_type ; fd_typedef = _ } -> fd_type) field ==
;   sd.field_desc.fd_type field
; Context: While encoding a query
; While typechecking the top-level declaration ‘let struct_field’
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
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)))
       (HasType
        @x4
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1))))
      ;; def=Pulse.C.Types.UserStruct.fsti(193,2-197,36); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
      (and
       ;; def=Pulse.C.Types.UserStruct.fsti(193,2-197,36); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (Pulse.C.Types.Base.ref
            (ApplyTT
             (let
               ((@lb6 (let ((@lb6 @x1)) (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc @lb6))))
              (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @lb6))
             @x4)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
               (Pulse.C.Types.UserStruct.field_t
                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
             @x4)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=Pulse.C.Types.UserStruct.fsti(77,39-187,5); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
              (= (FStar.Ghost.reveal U_zero @x0 @x2) @x6))
             ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType
                  @x7
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                     (Pulse.C.Types.UserStruct.field_t
                      (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                   @x4))
                 ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                 (Valid
                  ;; def=Pulse.C.Types.Base.fsti(59,21-59,38); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                  (Pulse.C.Types.Base.fractionable
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                      (Pulse.C.Types.UserStruct.field_t
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                    @x4)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                      (Pulse.C.Types.UserStruct.field_t
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                    @x4)
                   @x7))
                 ;; def=Pulse.C.Types.UserStruct.fsti(77,69-192,113); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                 (=
                  (Pulse.C.Types.Base.unknown
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                      (Pulse.C.Types.UserStruct.field_t
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                    @x4)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                      (Pulse.C.Types.UserStruct.field_t
                       (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                     (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                    @x4))
                  @x7))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 @x0)
                    ;; def=Pulse.C.Types.UserStruct.fsti(192,15-192,199); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                    (=
                     (Pulse.C.Types.UserStruct.set
                      U_zero
                      @x0
                      @x1
                      (FStar.Ghost.reveal U_zero @x0 @x2)
                      @x4
                      (Pulse.C.Types.Base.unknown
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                          (Pulse.C.Types.UserStruct.field_t
                           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                            U_zero
                            @x0
                            @x1)))
                         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                          U_zero
                          @x0
                          @x1))
                        @x4)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                          (Pulse.C.Types.UserStruct.field_t
                           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                            U_zero
                            @x0
                            @x1)))
                         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                          U_zero
                          @x0
                          @x1))
                        @x4)))
                     @x8))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (FStar.Ghost.erased U_zero @x0))
                       ;; def=Pulse.C.Types.Base.fsti(118,61-118,62); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                       (=
                        (FStar.Ghost.hide
                         U_zero
                         @x0
                         (Pulse.C.Types.UserStruct.set
                          U_zero
                          @x0
                          @x1
                          (FStar.Ghost.reveal U_zero @x0 @x2)
                          @x4
                          (Pulse.C.Types.Base.unknown
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                              (Pulse.C.Types.UserStruct.field_t
                               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                U_zero
                                @x0
                                @x1)))
                             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                              U_zero
                              @x0
                              @x1))
                            @x4)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                              (Pulse.C.Types.UserStruct.field_t
                               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                U_zero
                                @x0
                                @x1)))
                             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                              U_zero
                              @x0
                              @x1))
                            @x4))))
                        @x9))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Pulse.Lib.Core.slprop)
                          ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                          (=
                           (Pulse.C.Types.Base.pts_to
                            @x0
                            (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)
                            @x3
                            (FStar.Ghost.hide
                             U_zero
                             @x0
                             (Pulse.C.Types.UserStruct.set
                              U_zero
                              @x0
                              @x1
                              (FStar.Ghost.reveal U_zero @x0 @x2)
                              @x4
                              (Pulse.C.Types.Base.unknown
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                  (Pulse.C.Types.UserStruct.field_t
                                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                    U_zero
                                    @x0
                                    @x1)))
                                 (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                  U_zero
                                  @x0
                                  @x1))
                                @x4)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                                  (Pulse.C.Types.UserStruct.field_t
                                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                    U_zero
                                    @x0
                                    @x1)))
                                 (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                  U_zero
                                  @x0
                                  @x1))
                                @x4)))))
                           @x10))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType
                              @x11
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                                 (Pulse.C.Types.UserStruct.field_t
                                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields
                                   U_zero
                                   @x0
                                   @x1)))
                                (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc
                                 U_zero
                                 @x0
                                 @x1))
                               @x4))
                             ;; def=Pulse.C.Types.UserStruct.fsti(192,126-192,199); use=Pulse.C.Types.UserStruct.fsti(193,2-197,36)
                             (=
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok
                                   U_zero)
                                  @x0)
                                 @x1)
                                (FStar.Ghost.reveal U_zero @x0 @x2))
                               @x4)
                              @x11))
                            ;; def=Pulse.C.Types.UserStruct.fsti(192,183-192,199); use=Pulse.C.Types.UserStruct.fsti(192,183-192,199)
                            (or
                             label_1
                             (HasType
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok
                                   U_zero)
                                  @x0)
                                 @x1)
                                (FStar.Ghost.reveal U_zero @x0 @x2))
                               @x4)
                              (ApplyTT
                               (let
                                 ((@lb12
                                   (let ((@lb12 @x1))
                                    (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc @lb12))))
                                (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @lb12))
                               @x4))))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Pulse.C.Types.UserStruct.fsti(176,4-176,38); use=Pulse.C.Types.UserStruct.fsti(197,4-197,36)
       (or
        label_2
        ;; def=Pulse.C.Types.UserStruct.fsti(176,4-176,38); use=Pulse.C.Types.UserStruct.fsti(197,4-197,36)
        (=
         (ApplyTT
          (let ((@lb5 (let ((@lb5 @x1)) (Pulse.C.Types.UserStruct.Mkstruct_def_@field_desc @lb5))))
           (Pulse.C.Types.Struct.Aux.Mkfield_description_gen_t_@fd_type @lb5))
          @x4)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.struct_field, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)






(declare-fun Tm_refine_aabf755b5035b890130acccc33d383b3 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aabf755b5035b890130acccc33d383b3))
  :named refinement_kinding_Tm_refine_aabf755b5035b890130acccc33d383b3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero) @x2)
          @x3)
         (FStar.Ghost.reveal U_zero @x2 @x4))
        @x5)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x2 @x3)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x2 @x3))
         @x5)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x2 @x3)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x2 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_aabf755b5035b890130acccc33d383b3))
  :named refinement_interpretation_Tm_refine_aabf755b5035b890130acccc33d383b3))
; haseq for Tm_refine_aabf755b5035b890130acccc33d383b3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_aabf755b5035b890130acccc33d383b3))
  :named haseqTm_refine_aabf755b5035b890130acccc33d383b3))



; Encoding query formula : forall (t: Type0)
;   (sd: Pulse.C.Types.UserStruct.struct_def t)
;   (v: FStar.Ghost.erased t)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.UserStruct.struct_typedef sd))
;   (field: Pulse.C.Types.UserStruct.field_t sd.fields)
;   (v': FStar.Ghost.erased (sd.field_desc.fd_type field))
;   (r': Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field))
;   (__: Prims.squash (sd.get v field == Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)))
; .
;   sd.get v field == Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)
; Context: While encoding a query
; @Pulse.C.Types.UserStruct.fsti(234,2-234,27): st
; @Pulse.C.Types.UserStruct.fsti(234,2-234,27): Tm_ST
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): check_bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_Bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): check_bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_Bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.UserStruct.unstruct_field_alt] (...)’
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
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)))
       (HasType
        @x4
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
       (HasType
        @x5
        (FStar.Ghost.erased
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))
       (HasType @x7 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x4)))
      ;; def=Pulse.C.Types.UserStruct.fsti(56,2-234,24); use=Pulse.C.Types.UserStruct.fsti(56,2-234,24)
      (or
       label_1
       ;; def=Pulse.C.Types.UserStruct.fsti(56,2-234,24); use=Pulse.C.Types.UserStruct.fsti(56,2-234,24)
       (=
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero) @x0)
           @x1)
          (FStar.Ghost.reveal U_zero @x0 @x2))
         @x4)
        (Pulse.C.Types.Base.unknown
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.unstruct_field_alt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)






(declare-fun Tm_refine_aabf755b5035b890130acccc33d383b3 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aabf755b5035b890130acccc33d383b3))
  :named refinement_kinding_Tm_refine_aabf755b5035b890130acccc33d383b3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero) @x2)
          @x3)
         (FStar.Ghost.reveal U_zero @x2 @x4))
        @x5)
       (Pulse.C.Types.Base.unknown
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x2 @x3)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x2 @x3))
         @x5)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
           (Pulse.C.Types.UserStruct.field_t
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x2 @x3)))
          (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x2 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_aabf755b5035b890130acccc33d383b3))
  :named refinement_interpretation_Tm_refine_aabf755b5035b890130acccc33d383b3))
; haseq for Tm_refine_aabf755b5035b890130acccc33d383b3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-226,63); use=Pulse.C.Types.UserStruct.fsti(56,2-226,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_aabf755b5035b890130acccc33d383b3))
  :named haseqTm_refine_aabf755b5035b890130acccc33d383b3))

(declare-fun Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))
  :named refinement_kinding_Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
      (=
       (FStar.Ghost.reveal U_zero @x2 @x3)
       (Pulse.C.Types.UserStruct.set
        U_zero
        @x2
        @x4
        (FStar.Ghost.reveal U_zero @x2 @x5)
        @x6
        (FStar.Ghost.reveal
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x2 @x4)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x2 @x4))
          @x6)
         @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))
  :named refinement_interpretation_Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))
; haseq for Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))
  :named haseqTm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3))

; Encoding query formula : forall (t: Type0) (sd: Pulse.C.Types.UserStruct.struct_def t) (v: FStar.Ghost.erased t)
;   (r: Pulse.C.Types.Base.ref (Pulse.C.Types.UserStruct.struct_typedef sd))
;   (field: Pulse.C.Types.UserStruct.field_t sd.fields)
;   (v': FStar.Ghost.erased (sd.field_desc.fd_type field))
;   (r': Pulse.C.Types.Base.ref (sd.field_desc.fd_typedef field))
;   (__: Prims.squash (sd.get v field == Pulse.C.Types.Base.unknown (sd.field_desc.fd_typedef field)))
;   (__: Prims.unit) (__: FStar.Ghost.erased t)
;   (__: Prims.squash (__ == Pulse.C.Types.UserStruct.set sd v field v')).
;   __ == Pulse.C.Types.UserStruct.set sd v field v'
; Context: While encoding a query
; @Pulse.C.Types.UserStruct.fsti(235,2-235,32): check_return
; @Pulse.C.Types.UserStruct.fsti(235,2-235,32): Tm_Return
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): check_bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_Bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): check_bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_Bind
; @Pulse.C.Types.UserStruct.fsti(234,2-235,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.C.Types.UserStruct.unstruct_field_alt] (...)’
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
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero @x0))
       (HasType @x3 (Pulse.C.Types.Base.ref @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)))
       (HasType
        @x4
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
       (HasType
        @x5
        (FStar.Ghost.erased
         U_zero
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))
       (HasType
        @x6
        (Pulse.C.Types.Base.ref
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
            (Pulse.C.Types.UserStruct.field_t
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
          @x4)))
       (HasType @x7 (Tm_refine_aabf755b5035b890130acccc33d383b3 @x0 @x1 @x2 @x4))
       (HasType @x8 Prims.unit)
       (HasType @x9 (FStar.Ghost.erased U_zero @x0))
       (HasType @x10 (Tm_refine_d0dd4e8b667b1834ddad8ea12a55c7c3 @x0 @x9 @x1 @x2 @x4 @x5)))
      ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
      (or
       label_1
       ;; def=Pulse.C.Types.UserStruct.fsti(49,4-231,42); use=Pulse.C.Types.UserStruct.fsti(56,2-231,42)
       (=
        (FStar.Ghost.reveal U_zero @x0 @x9)
        (Pulse.C.Types.UserStruct.set
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero @x0 @x2)
         @x4
         (FStar.Ghost.reveal
          U_zero
          (ApplyTT
           (ApplyTT
            (ApplyTT
             Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
             (Pulse.C.Types.UserStruct.field_t
              (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
            (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
           @x4)
          @x5)))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.unstruct_field_alt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun Pulse.C.Types.Base.mk_fraction (Term Term Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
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
; Lemma: Pulse.C.Types.UserStruct.fractionable_struct
;;; Fact-ids: Name Pulse.C.Types.UserStruct.fractionable_struct; Namespace Pulse.C.Types.UserStruct
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
      (HasType @x2 @x0))
     ;; def=Pulse.C.Types.UserStruct.fsti(244,2-244,123); use=Pulse.C.Types.UserStruct.fsti(244,2-244,123)
     (iff
      ;; def=Pulse.C.Types.UserStruct.fsti(244,3-244,37); use=Pulse.C.Types.UserStruct.fsti(244,3-244,37)
      (Valid
       ;; def=Pulse.C.Types.UserStruct.fsti(244,3-244,37); use=Pulse.C.Types.UserStruct.fsti(244,3-244,37)
       (Pulse.C.Types.Base.fractionable @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1) @x2))
      ;; def=Pulse.C.Types.UserStruct.fsti(244,43-244,122); use=Pulse.C.Types.UserStruct.fsti(244,43-244,122)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (Pulse.C.Types.UserStruct.field_t
           (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
         ;; def=Pulse.C.Types.UserStruct.fsti(244,59-244,121); use=Pulse.C.Types.UserStruct.fsti(244,59-244,121)
         (Valid
          ;; def=Pulse.C.Types.UserStruct.fsti(244,59-244,121); use=Pulse.C.Types.UserStruct.fsti(244,59-244,121)
          (Pulse.C.Types.Base.fractionable
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
            @x3)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
              (Pulse.C.Types.UserStruct.field_t
               (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
             (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
            @x3)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero) @x0)
              @x1)
             @x2)
            @x3))))
        :qid lemma_Pulse.C.Types.UserStruct.fractionable_struct.1))))
    :pattern
     ((Pulse.C.Types.Base.fractionable @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1) @x2))
    :qid lemma_Pulse.C.Types.UserStruct.fractionable_struct))
  :named lemma_Pulse.C.Types.UserStruct.fractionable_struct))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (t: Type0)
;   (sd: Pulse.C.Types.UserStruct.struct_def t)
;   (s: t)
;   (p: PulseCore.FractionalPermission.perm)
;   (field: Pulse.C.Types.UserStruct.field_t sd.fields)
;   (_: Prims.squash (Pulse.C.Types.Base.fractionable (Pulse.C.Types.UserStruct.struct_typedef sd) s))
; .
;   (* - Could not prove post-condition *)
;   Pulse.C.Types.Base.fractionable (Pulse.C.Types.UserStruct.struct_typedef sd) s /\
;   (forall (ghost_result: t).
;       (p <=. 1.0R ==>
;         Pulse.C.Types.Base.fractionable (Pulse.C.Types.UserStruct.struct_typedef sd) ghost_result) ==>
;       Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.UserStruct.struct_typedef sd) s p ==
;       ghost_result ==>
;       (forall (any_result: sd.field_desc.fd_type field).
;           sd.get (Pulse.C.Types.Base.mk_fraction (Pulse.C.Types.UserStruct.struct_typedef sd) s p)
;             field ==
;           any_result ==>
;           Pulse.C.Types.Base.fractionable (sd.field_desc.fd_typedef field) (sd.get s field)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val Pulse.C.Types.UserStruct.mk_fraction_struct’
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
   ;; def=Pulse.C.Types.UserStruct.fsti(247,0-256,63); use=Pulse.C.Types.UserStruct.fsti(247,0-256,63)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Pulse.C.Types.UserStruct.struct_def U_zero @x0))
       (HasType @x2 @x0)
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType
        @x4
        (Pulse.C.Types.UserStruct.field_t
         (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
       (HasType
        @x5
        (Prims.squash
         (Pulse.C.Types.Base.fractionable @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1) @x2))))
      ;; def=Prims.fst(453,29-453,100); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
      (and
       ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
       (or
        label_1
        ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
        (Valid
         ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
         (Pulse.C.Types.Base.fractionable @x0 (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1) @x2)))
       ;; def=Prims.fst(453,36-453,100); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=Pulse.C.Types.Base.fsti(40,21-40,53); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
           (implies
            ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,21-40,31); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
             (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
            ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
            (Valid
             ;; def=Pulse.C.Types.Base.fsti(40,36-40,53); use=Pulse.C.Types.UserStruct.fsti(255,20-255,31)
             (Pulse.C.Types.Base.fractionable
              @x0
              (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)
              @x6)))
           ;; def=Pulse.C.Types.UserStruct.fsti(255,11-255,130); use=Pulse.C.Types.UserStruct.fsti(255,11-255,130)
           (=
            (Pulse.C.Types.Base.mk_fraction
             @x0
             (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)
             @x2
             @x3)
            @x6))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.C.Types.UserStruct.fsti(255,11-255,130)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType
               @x7
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                  (Pulse.C.Types.UserStruct.field_t
                   (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                 (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                @x4))
              ;; def=Prims.fst(160,41-160,42); use=Pulse.C.Types.UserStruct.fsti(255,11-255,130)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero) @x0)
                  @x1)
                 (Pulse.C.Types.Base.mk_fraction
                  @x0
                  (Pulse.C.Types.UserStruct.struct_typedef @x0 @x1)
                  @x2
                  @x3))
                @x4)
               @x7))
             ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,66-255,77)
             (or
              label_2
              ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,66-255,77)
              (Valid
               ;; def=Pulse.C.Types.Base.fsti(39,12-39,31); use=Pulse.C.Types.UserStruct.fsti(255,66-255,77)
               (Pulse.C.Types.Base.fractionable
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_type@tok
                   (Pulse.C.Types.UserStruct.field_t
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   Pulse.C.Types.Struct.Aux.__proj__Mkfield_description_gen_t__item__fd_typedef@tok
                   (Pulse.C.Types.UserStruct.field_t
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__fields U_zero @x0 @x1)))
                  (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__field_desc U_zero @x0 @x1))
                 @x4)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (Pulse.C.Types.UserStruct.__proj__Mkstruct_def__item__get@tok U_zero)
                    @x0)
                   @x1)
                  @x2)
                 @x4)))))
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

; QUERY ID: (Pulse.C.Types.UserStruct.mk_fraction_struct, 1)
; STATUS: unsat
