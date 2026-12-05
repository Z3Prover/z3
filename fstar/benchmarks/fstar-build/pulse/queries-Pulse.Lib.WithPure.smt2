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
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.WithPure.with_pure (Term Term) Term)
(declare-fun Tm_abs_54bfecc8f502f85f38664cd669e7ab6f (Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: Prims.squash p -> slprop
(declare-fun Tm_arrow_ee741cbc00a45187f63842197eaf9bcc (Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
; interpretation_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc
;;; Fact-ids: Name Pulse.Lib.Core.elim_pure_explicit; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-720,22); use=Pulse.Lib.Core.fsti(720,2-720,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
     (and
      ;; def=Pulse.Lib.Core.fsti(460,15-720,22); use=Pulse.Lib.Core.fsti(720,2-720,11)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x2) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc))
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
; Equation for Pulse.Lib.WithPure.with_pure
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure; Namespace Pulse.Lib.WithPure
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(7,4-7,13); use=Pulse.Lib.WithPure.fst(7,4-7,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.WithPure.with_pure @x0 @x1)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Prims.squash @x0)
      (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x0 @x1)))
    :pattern ((Pulse.Lib.WithPure.with_pure @x0 @x1))
    :qid defn_equation_Pulse.Lib.WithPure.with_pure))
  :named defn_equation_Pulse.Lib.WithPure.with_pure))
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
; Equation for Pulse.Lib.WithPure.with_pure
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure; Namespace Pulse.Lib.WithPure
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(7,4-7,13); use=Pulse.Lib.WithPure.fst(7,4-7,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (Pulse.Lib.WithPure.with_pure @x0 @x1))
     ;; def=Pulse.Lib.WithPure.fst(11,2-11,16); use=Pulse.Lib.WithPure.fst(11,2-11,16)
     (Valid
      ;; def=Pulse.Lib.WithPure.fst(11,2-11,16); use=Pulse.Lib.WithPure.fst(11,2-11,16)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Prims.squash @x0)
       (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x0 @x1))))
    :pattern ((Pulse.Lib.WithPure.with_pure @x0 @x1))
    :qid equation_Pulse.Lib.WithPure.with_pure))
  :named equation_Pulse.Lib.WithPure.with_pure))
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
; interpretation_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure; Namespace Pulse.Lib.WithPure
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(11,13-11,16); use=Pulse.Lib.WithPure.fst(11,13-11,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x1 @x2) @x0) (ApplyTT @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f))
  :named interpretation_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f))
; kinding_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc
;;; Fact-ids: Name Pulse.Lib.Core.elim_pure_explicit; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-720,22); use=Pulse.Lib.Core.fsti(720,2-720,11)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc))
  :named kinding_Tm_arrow_ee741cbc00a45187f63842197eaf9bcc))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: Pulse.Lib.Core.timeless_exists
;;; Fact-ids: Name Pulse.Lib.Core.timeless_exists; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fsti(99,14-99,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
         (Valid
          ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
          (Pulse.Lib.Core.timeless (ApplyTT @x2 @x3))))
        :qid lemma_Pulse.Lib.Core.timeless_exists.1)))
     ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.Core.timeless_exists))
  :named lemma_Pulse.Lib.Core.timeless_exists))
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
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,6-95,13); use=Pulse.Lib.Core.fsti(95,6-95,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.op_exists_Star))
  :named typing_Pulse.Lib.Core.op_exists_Star))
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
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure; Namespace Pulse.Lib.WithPure
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(7,4-7,13); use=Pulse.Lib.WithPure.fst(7,4-7,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0)))
     (HasType (Pulse.Lib.WithPure.with_pure @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.WithPure.with_pure @x0 @x1))
    :qid typing_Pulse.Lib.WithPure.with_pure))
  :named typing_Pulse.Lib.WithPure.with_pure))
; typing_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure; Namespace Pulse.Lib.WithPure
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(11,13-11,16); use=Pulse.Lib.WithPure.fst(11,13-11,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x0 @x1)
     (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
    :pattern ((Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x0 @x1))
    :qid typing_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f))
  :named typing_Tm_abs_54bfecc8f502f85f38664cd669e7ab6f))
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



; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (s: Prims.squash p). Pulse.Lib.Core.timeless (v s)) /\
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.WithPure.with_pure p v) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.WithPure.with_pure p v == (exists* (h: Prims.squash p). v h) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let with_pure_timeless’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.WithPure.fst(19,18-19,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Prims.squash @x0))
             ;; def=Pulse.Lib.WithPure.fst(19,28-19,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
             (Valid
              ;; def=Pulse.Lib.WithPure.fst(19,28-19,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
              (Pulse.Lib.Core.timeless (ApplyTT @x1 @x3))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.WithPure.fst(22,2-22,49)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.WithPure.fst(20,18-20,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
              (or
               label_2
               ;; def=Pulse.Lib.WithPure.fst(20,18-20,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
               (Valid
                ;; def=Pulse.Lib.WithPure.fst(20,18-20,42); use=Pulse.Lib.WithPure.fst(22,2-22,49)
                (Pulse.Lib.Core.timeless (Pulse.Lib.WithPure.with_pure @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.WithPure.fst(22,2-22,49)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=Pulse.Lib.WithPure.fst(22,14-22,49); use=Pulse.Lib.WithPure.fst(22,2-22,13)
             (=
              (Pulse.Lib.WithPure.with_pure @x0 @x1)
              (Pulse.Lib.Core.op_exists_Star
               U_zero
               (Prims.squash @x0)
               (Tm_abs_54bfecc8f502f85f38664cd669e7ab6f @x0 @x1))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.WithPure.fst(22,2-22,49)
             (ApplyTT @x2 @x3)))
           :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.WithPure.with_pure_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Loc.loc_id () Term)
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fsti(21,20-21,34): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fsti(19,0-21,44): post_hint_typing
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(19,50-19,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(19,50-19,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(19,50-19,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: Prims.prop).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (x: Prims.unit).
;       (* - Could not prove post-condition *)
;       forall (_: Prims.squash p). (* - Could not prove post-condition *) p
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.WithPure.on_with_pure_elim’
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
   ;; def=Pulse.Lib.WithPure.fsti(19,0-21,44); use=Pulse.Lib.WithPure.fsti(19,0-21,44)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.WithPure.fsti(19,27-21,34); use=Pulse.Lib.WithPure.fsti(19,27-21,34)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.prop)
         ;; def=Pulse.Lib.WithPure.fsti(19,33-21,34); use=Pulse.Lib.WithPure.fsti(19,33-21,34)
         (forall ((@x2 Term) (@x3 Term))
          (! (implies
            (and
             (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
             (HasType @x3 Prims.unit))
            ;; def=Pulse.Lib.WithPure.fsti(21,20-21,34); use=Pulse.Lib.WithPure.fsti(21,20-21,34)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Prims.squash @x1))
               ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(21,40-21,42)
               (or
                label_1
                ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(19,50-19,51)
                (Valid
                 ;; def=Pulse.Lib.WithPure.fsti(19,50-19,51); use=Pulse.Lib.WithPure.fsti(19,50-19,51)
                 @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(26,20-26,34): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(28,2-35,3): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.Send.fsti(78,59-78,72): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(28,85-35,3): post_hint_typing
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ecc5a94eff0a330079d4d9705757584d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= @x2 (FStar.Ghost.reveal U_zero (Prims.squash @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; haseq for Tm_refine_ecc5a94eff0a330079d4d9705757584d
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2))))
    :qid haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (_h6: FStar.Ghost.erased (Prims.squash p))
;   (h': Prims.squash p)
;   (__: Prims.squash (h' == _h6)).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(33,19-33,23): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(33,4-33,23): check_rewrite
; @Pulse.Lib.WithPure.fst(33,4-33,23): Tm_Rewrite
; @Pulse.Lib.WithPure.fst(33,4-33,23): check_bind
; @Pulse.Lib.WithPure.fst(33,4-33,23): Tm_Bind
; @Pulse.Lib.WithPure.fst(33,4-33,23): check_assert
; @Pulse.Lib.WithPure.fst(33,4-33,23): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(31,23-34,20): check_bind
; @Pulse.Lib.WithPure.fst(31,23-34,20): check_tot_bind
; @Pulse.Lib.WithPure.fst(31,23-34,20): Tm_TotBind
; @Pulse.Lib.WithPure.fst(31,4-31,22): check_assert
; @Pulse.Lib.WithPure.fst(31,4-31,22): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(30,4-30,24): check_assert
; @Pulse.Lib.WithPure.fst(30,4-30,24): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(29,4-34,20): check_bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_Bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): check_bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_Bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_ForwardJumpLabel
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (Prims.squash @x1)))
       (HasType @x7 (Prims.squash @x1))
       (HasType @x8 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x7 @x1 @x6)))
      ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ecc5a94eff0a330079d4d9705757584d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= @x2 (FStar.Ghost.reveal U_zero (Prims.squash @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; haseq for Tm_refine_ecc5a94eff0a330079d4d9705757584d
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2))))
    :qid haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit)
;   (_h6: FStar.Ghost.erased (Prims.squash p))
;   (h': Prims.squash p)
;   (__: Prims.squash (h' == _h6)).
;   v _h6 == v ()
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (Prims.squash @x1)))
       (HasType @x7 (Prims.squash @x1))
       (HasType @x8 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x7 @x1 @x6)))
      ;; def=Pulse.Lib.WithPure.fst(33,12-33,23); use=Pulse.Lib.WithPure.fst(33,12-33,23)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(33,12-33,23); use=Pulse.Lib.WithPure.fst(33,12-33,23)
       (= (ApplyTT @x2 (FStar.Ghost.reveal U_zero (Prims.squash @x1) @x6)) (ApplyTT @x2 Tm_unit))))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ecc5a94eff0a330079d4d9705757584d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_kinding_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (= @x2 (FStar.Ghost.reveal U_zero (Prims.squash @x3) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named refinement_interpretation_Tm_refine_ecc5a94eff0a330079d4d9705757584d))
; haseq for Tm_refine_ecc5a94eff0a330079d4d9705757584d
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x0 @x1 @x2))))
    :qid haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
  :named haseqTm_refine_ecc5a94eff0a330079d4d9705757584d))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id) (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit) (_: Prims.unit) (__: Prims.unit) (_h6: FStar.Ghost.erased (Prims.squash p))
;   (h': Prims.squash p) (__: Prims.squash (h' == _h6)) (__: Prims.unit) (__: Prims.unit).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(28,56-28,57): check_intro_with_pure
; @Pulse.Lib.WithPure.fst(34,4-34,19): st
; @Pulse.Lib.WithPure.fst(34,4-34,19): Tm_ST
; @Pulse.Lib.WithPure.fst(34,4-34,19): Tm_Return
; @Pulse.Lib.WithPure.fst(33,4-33,23): check_bind
; @Pulse.Lib.WithPure.fst(33,4-33,23): Tm_Bind
; @Pulse.Lib.WithPure.fst(33,4-33,23): check_assert
; @Pulse.Lib.WithPure.fst(33,4-33,23): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(31,23-34,20): check_bind
; @Pulse.Lib.WithPure.fst(31,23-34,20): check_tot_bind
; @Pulse.Lib.WithPure.fst(31,23-34,20): Tm_TotBind
; @Pulse.Lib.WithPure.fst(31,4-31,22): check_assert
; @Pulse.Lib.WithPure.fst(31,4-31,22): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(30,4-30,24): check_assert
; @Pulse.Lib.WithPure.fst(30,4-30,24): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(29,4-34,20): check_bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_Bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): check_bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_Bind
; @Pulse.Lib.WithPure.fst(29,4-34,20): Tm_ForwardJumpLabel
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (FStar.Ghost.erased U_zero (Prims.squash @x1)))
       (HasType @x7 (Prims.squash @x1))
       (HasType @x8 (Tm_refine_ecc5a94eff0a330079d4d9705757584d @x7 @x1 @x6))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.WithPure.fst(28,56-28,57); use=Pulse.Lib.WithPure.fst(28,56-28,57)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(28,56-28,57); use=Pulse.Lib.WithPure.fst(28,56-28,57)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(28,56-28,57); use=Pulse.Lib.WithPure.fst(28,56-28,57)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (_: Prims.unit)
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 7)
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
(declare-fun Pulse.Lib.Core.loc (Term) Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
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
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
; haseq for Tm_refine_871d4c483a400b90d0aaa19c61422280
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_871d4c483a400b90d0aaa19c61422280))
   (Valid (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)))
  :named haseqTm_refine_871d4c483a400b90d0aaa19c61422280))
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
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; Lemma: Pulse.Lib.Core.timeless_on
;;; Fact-ids: Name Pulse.Lib.Core.timeless_on; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_on))
  :named lemma_Pulse.Lib.Core.timeless_on))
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
; Lemma: Pulse.Lib.WithPure.with_pure_timeless
;;; Fact-ids: Name Pulse.Lib.WithPure.with_pure_timeless; Namespace Pulse.Lib.WithPure
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.prop)
      (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
      ;; def=Pulse.Lib.WithPure.fsti(15,18-15,42); use=Pulse.Lib.WithPure.fst(16,4-16,22)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Prims.squash @x0))
         ;; def=Pulse.Lib.WithPure.fsti(15,28-15,42); use=Pulse.Lib.WithPure.fst(16,4-16,22)
         (Valid
          ;; def=Pulse.Lib.WithPure.fsti(15,28-15,42); use=Pulse.Lib.WithPure.fst(16,4-16,22)
          (Pulse.Lib.Core.timeless (ApplyTT @x1 @x2))))
        :qid lemma_Pulse.Lib.WithPure.with_pure_timeless.1)))
     ;; def=Pulse.Lib.WithPure.fsti(16,18-16,42); use=Pulse.Lib.WithPure.fst(16,4-16,22)
     (Valid
      ;; def=Pulse.Lib.WithPure.fsti(16,18-16,42); use=Pulse.Lib.WithPure.fst(16,4-16,22)
      (Pulse.Lib.Core.timeless (Pulse.Lib.WithPure.with_pure @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.WithPure.with_pure @x0 @x1)))
    :qid lemma_Pulse.Lib.WithPure.with_pure_timeless))
  :named lemma_Pulse.Lib.WithPure.with_pure_timeless))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(75,22-75,45); use=Pulse.Lib.Core.fsti(75,22-75,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
       (Pulse.Lib.Core.timeless @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :qid refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
  :named refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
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
;;; Fact-ids: Name Pulse.Lib.Core.loc; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(524,4-524,7); use=Pulse.Lib.Core.fsti(524,4-524,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Core.loc @x0) Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.Core.loc @x0))
    :qid typing_Pulse.Lib.Core.loc))
  :named typing_Pulse.Lib.Core.loc))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(530,4-530,6); use=Pulse.Lib.Core.fsti(530,4-530,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.on @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid typing_Pulse.Lib.Core.on))
  :named typing_Pulse.Lib.Core.on))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
(push) ;; push{1
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_24558e5ed3f6e44906e18b29149a8fdc (Term Term Term) Term)
; typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(28,68-28,70); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2)
     (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
    :pattern ((Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2))
    :qid typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
; interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(28,68-28,70); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.on @x2 (ApplyTT @x3 Tm_unit)))
    :pattern ((ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))

(declare-fun Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 (Term Term Term) Term)
; typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x0 @x1 @x2))
    :qid typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
  :named typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
; interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x1)
      (Pulse.Lib.WithPure.with_pure @x2 (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x2 @x1 @x3))))
    :pattern ((ApplyTT (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
  :named interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
; _: unit   -> ghost fn        requires loc l ** on l (with_pure p v)        ensures loc l ** with_pure p (fun _ -> on l (v ()))
(declare-fun Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 (Term Term Term) Term)
; kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x1)
            (Pulse.Lib.Core.on @x1 (Pulse.Lib.WithPure.with_pure @x2 @x3)))
           (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; __: unit -> _: unit   -> ghost fn        requires loc l ** on l (with_pure p v)        ensures loc l ** with_pure p (fun _ -> on l (v ()))
(declare-fun Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f (Term Term Term) Term)
; kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** Pulse.Lib.Core.on l (Pulse.Lib.WithPure.with_pure p v)
;            ensures
;              Pulse.Lib.Core.loc l **
;              Pulse.Lib.WithPure.with_pure p (fun _ -> Pulse.Lib.Core.on l (v ()))))
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(28,2-35,3): core_check_term_at_type
; @Pulse.Lib.WithPure.fst(28,2-35,3): st
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ST
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2))
       (HasType @x4 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(24,50-24,51); use=Pulse.Lib.WithPure.fst(24,50-24,51)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_24558e5ed3f6e44906e18b29149a8fdc (Term Term Term) Term)
; typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(28,68-28,70); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2)
     (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
    :pattern ((Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2))
    :qid typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
; interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(28,68-28,70); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.on @x2 (ApplyTT @x3 Tm_unit)))
    :pattern ((ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))

(declare-fun Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 (Term Term Term) Term)
; typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x0 @x1 @x2))
    :qid typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
  :named typing_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
; interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x1)
      (Pulse.Lib.WithPure.with_pure @x2 (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x2 @x1 @x3))))
    :pattern ((ApplyTT (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
  :named interpretation_Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68))
; _: unit   -> ghost fn        requires loc l ** on l (with_pure p v)        ensures loc l ** with_pure p (fun _ -> on l (v ()))
(declare-fun Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 (Term Term Term) Term)
; kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named kinding_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(28,2-28,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x1)
            (Pulse.Lib.Core.on @x1 (Pulse.Lib.WithPure.with_pure @x2 @x3)))
           (Tm_abs_d86dabd3766ae2a5c62b19aa01a11f68 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02))
; __: unit -> _: unit   -> ghost fn        requires loc l ** on l (with_pure p v)        ensures loc l ** with_pure p (fun _ -> on l (v ()))
(declare-fun Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f (Term Term Term) Term)
; kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named kinding_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_06dafcfa5bad9aa7f246c48caf999a02 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires Pulse.Lib.Core.loc l ** Pulse.Lib.Core.on l (Pulse.Lib.WithPure.with_pure p v)
;            ensures
;              Pulse.Lib.Core.loc l **
;              Pulse.Lib.WithPure.with_pure p (fun _ -> Pulse.Lib.Core.on l (v ()))))
;   (_fret: Prims.unit)
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(26,20-26,21): check_intro_with_pure
; @Pulse.Lib.WithPure.fst(28,2-35,3): st
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ST
; @Pulse.Lib.WithPure.fst(28,2-35,3): check_bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(28,2-35,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_elim] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 (Tm_arrow_2944ea7073b3ba28a0add546b19e1b4f @x0 @x1 @x2))
       (HasType @x4 Prims.unit)
       (HasType @x5 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(26,20-26,21); use=Pulse.Lib.WithPure.fst(26,20-26,21)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(26,20-26,21); use=Pulse.Lib.WithPure.fst(26,20-26,21)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(26,20-26,21); use=Pulse.Lib.WithPure.fst(26,20-26,21)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_elim, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fsti(24,33-24,35): check_term_with_expected_type_and_effect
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(23,51-23,52)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(23,51-23,52)
       (Valid
        ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(23,51-23,52)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: Prims.prop).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (_: Prims.squash p).
;         (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.WithPure.on_with_pure_intro’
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
   ;; def=Pulse.Lib.WithPure.fsti(23,0-25,30); use=Pulse.Lib.WithPure.fsti(23,0-25,30)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.WithPure.fsti(23,28-25,12); use=Pulse.Lib.WithPure.fsti(23,28-25,12)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.prop)
         ;; def=Pulse.Lib.WithPure.fsti(23,34-25,12); use=Pulse.Lib.WithPure.fsti(23,34-25,12)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
            ;; def=Pulse.Lib.WithPure.fsti(23,44-25,12); use=Pulse.Lib.WithPure.fsti(23,44-25,12)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Prims.squash @x1))
               ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(24,41-24,43)
               (or
                label_1
                ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(23,51-23,52)
                (Valid
                 ;; def=Pulse.Lib.WithPure.fsti(23,51-23,52); use=Pulse.Lib.WithPure.fsti(23,51-23,52)
                 @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (_: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(39,33-39,35): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 (Prims.squash @x1)))
      ;; def=Pulse.Lib.WithPure.fst(38,51-38,52); use=Pulse.Lib.WithPure.fst(38,51-38,52)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(38,51-38,52); use=Pulse.Lib.WithPure.fst(38,51-38,52)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(38,51-38,52); use=Pulse.Lib.WithPure.fst(38,51-38,52)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_intro, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_24558e5ed3f6e44906e18b29149a8fdc (Term Term Term) Term)
; typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(42,45-42,47); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2)
     (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
    :pattern ((Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x0 @x1 @x2))
    :qid typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named typing_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
; interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.WithPure.fst(42,45-42,47); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.on @x2 (ApplyTT @x3 Tm_unit)))
    :pattern ((ApplyTT (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))
  :named interpretation_Tm_abs_24558e5ed3f6e44906e18b29149a8fdc))

(declare-fun Tm_abs_3420e71887a313c3a706dadae0765a77 (Term Term Term) Term)
; typing_Tm_abs_3420e71887a313c3a706dadae0765a77
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3420e71887a313c3a706dadae0765a77 @x0 @x1 @x2)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_3420e71887a313c3a706dadae0765a77 @x0 @x1 @x2))
    :qid typing_Tm_abs_3420e71887a313c3a706dadae0765a77))
  :named typing_Tm_abs_3420e71887a313c3a706dadae0765a77))
; interpretation_Tm_abs_3420e71887a313c3a706dadae0765a77
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,59-78,72); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3420e71887a313c3a706dadae0765a77 @x1 @x2 @x3) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.loc @x1)
      (Pulse.Lib.Core.on @x1 (Pulse.Lib.WithPure.with_pure @x2 @x3))))
    :pattern ((ApplyTT (Tm_abs_3420e71887a313c3a706dadae0765a77 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3420e71887a313c3a706dadae0765a77))
  :named interpretation_Tm_abs_3420e71887a313c3a706dadae0765a77))
; _: unit   -> ghost fn        requires loc l ** with_pure p (fun _ -> on l (v ()))        ensures loc l ** on l (with_pure p v)
(declare-fun Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df (Term Term Term) Term)
; kinding_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
  :named kinding_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
; interpretation_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(42,2-42,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.Send.fsti(78,8-78,25); use=Pulse.Lib.WithPure.fst(42,2-42,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType
          (ApplyTT @x0 @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.op_Star_Star
            (Pulse.Lib.Core.loc @x1)
            (Pulse.Lib.WithPure.with_pure @x2 (Tm_abs_24558e5ed3f6e44906e18b29149a8fdc @x2 @x1 @x3)))
           (Tm_abs_3420e71887a313c3a706dadae0765a77 @x1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df))
; __: unit -> _: unit   -> ghost fn        requires loc l ** with_pure p (fun _ -> on l (v ()))        ensures loc l ** on l (with_pure p v)
(declare-fun Tm_arrow_984f6737343f3c16a679b01b21aa53d7 (Term Term Term) Term)
; kinding_Tm_arrow_984f6737343f3c16a679b01b21aa53d7
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
  :named kinding_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
; pretyping
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x2 @x3 @x4)))
    :qid Pulse.Lib.WithPure_pre_typing_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
  :named Pulse.Lib.WithPure_pre_typing_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
; interpretation_Tm_arrow_984f6737343f3c16a679b01b21aa53d7
;;; Fact-ids: 
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x1 @x2 @x3))
     (and
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 Prims.unit)
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_9b39304ca0803e4fe2ae23f11b2c26df @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_984f6737343f3c16a679b01b21aa53d7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x1 @x2 @x3)))
    :qid Pulse.Lib.WithPure_interpretation_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
  :named Pulse.Lib.WithPure_interpretation_Tm_arrow_984f6737343f3c16a679b01b21aa53d7))
; Encoding query formula : forall (l: Pulse.Lib.Loc.loc_id)
;   (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (_: Prims.squash p)
;   (f:
;   (__: Prims.unit -> _: Prims.unit
;       -> ghost fn
;            requires
;              Pulse.Lib.Core.loc l **
;              Pulse.Lib.WithPure.with_pure p (fun _ -> Pulse.Lib.Core.on l (v ()))
;            ensures Pulse.Lib.Core.loc l ** Pulse.Lib.Core.on l (Pulse.Lib.WithPure.with_pure p v))).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(42,33-42,34): check_intro_with_pure
; @Pulse.Lib.WithPure.fst(42,2-46,3): st
; @Pulse.Lib.WithPure.fst(42,2-46,3): Tm_ST
; @Pulse.Lib.WithPure.fst(42,2-46,3): check_bind
; @Pulse.Lib.WithPure.fst(42,2-46,3): Tm_Bind
; @Pulse.Lib.WithPure.fst(42,2-46,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.on_with_pure_intro] (...)’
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
       (HasType @x0 Pulse.Lib.Loc.loc_id)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x1))
       (HasType @x3 (Prims.squash @x1))
       (HasType @x4 (Tm_arrow_984f6737343f3c16a679b01b21aa53d7 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.WithPure.fst(42,33-42,34); use=Pulse.Lib.WithPure.fst(42,33-42,34)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(42,33-42,34); use=Pulse.Lib.WithPure.fst(42,33-42,34)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(42,33-42,34); use=Pulse.Lib.WithPure.fst(42,33-42,34)
        @x1)))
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

; QUERY ID: (Pulse.Lib.WithPure.on_with_pure_intro, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (_: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fsti(38,11-38,15): check_term_with_expected_type_and_effect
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(36,14-36,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(36,14-36,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(36,14-36,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.0, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (_: Prims.squash p).
;       (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.WithPure.intro_with_pure’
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
   ;; def=Pulse.Lib.WithPure.fsti(33,0-39,24); use=Pulse.Lib.WithPure.fsti(33,0-39,24)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.prop)
      ;; def=Pulse.Lib.WithPure.fsti(35,7-39,20); use=Pulse.Lib.WithPure.fsti(35,7-39,20)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
         ;; def=Pulse.Lib.WithPure.fsti(36,7-39,20); use=Pulse.Lib.WithPure.fsti(36,7-39,20)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Prims.squash @x0))
            ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(38,13-38,15)
            (or
             label_1
             ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(36,14-36,15)
             (Valid
              ;; def=Pulse.Lib.WithPure.fsti(36,14-36,15); use=Pulse.Lib.WithPure.fsti(36,14-36,15)
              @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.intro_with_pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (_: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(56,11-56,15): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.intro_with_pure] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(54,14-54,15); use=Pulse.Lib.WithPure.fst(54,14-54,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(54,14-54,15); use=Pulse.Lib.WithPure.fst(54,14-54,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(54,14-54,15); use=Pulse.Lib.WithPure.fst(54,14-54,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.intro_with_pure, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (s: Prims.squash p)
;   (__: Prims.unit).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(71,10-72,14): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(74,2-75,5): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.squash_single_coerce] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 Prims.unit))
      ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.squash_single_coerce, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (s: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(74,17-74,21): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_rewrite
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_Rewrite
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_Bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_assert
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(74,2-75,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.squash_single_coerce] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(68,14-68,15); use=Pulse.Lib.WithPure.fst(68,14-68,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.squash_single_coerce, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (s: Prims.squash p).
;   v s == v ()
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.squash_single_coerce] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(74,10-74,21); use=Pulse.Lib.WithPure.fst(74,10-74,21)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(74,10-74,21); use=Pulse.Lib.WithPure.fst(74,10-74,21)
       (= (ApplyTT @x1 @x2) (ApplyTT @x1 Tm_unit))))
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

; QUERY ID: (Pulse.Lib.WithPure.squash_single_coerce, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (s: Prims.squash p)
;   (__: Prims.unit).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(75,2-75,4): check_return
; @Pulse.Lib.WithPure.fst(75,2-75,4): Tm_Return
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_Bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_assert
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(74,2-75,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.squash_single_coerce] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 Prims.unit))
      ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.squash_single_coerce, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (s: Prims.squash p)
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (__: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(75,2-75,4): check_return
; @Pulse.Lib.WithPure.fst(75,2-75,4): Tm_Return
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_Bind
; @Pulse.Lib.WithPure.fst(74,2-74,21): check_assert
; @Pulse.Lib.WithPure.fst(74,2-74,21): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(74,2-75,5): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.squash_single_coerce] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0))
       (HasType @x3 Prims.unit)
       (HasType @x4 Prims.unit)
       (HasType @x5 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(71,15-71,16); use=Pulse.Lib.WithPure.fst(71,15-71,16)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.squash_single_coerce, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (__: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fsti(47,11-47,15): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fsti(41,0-47,15): post_hint_typing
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(44,14-44,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(44,14-44,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(44,14-44,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.0, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (x: Prims.squash p).
;     (* - Could not prove post-condition *) p
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.WithPure.elim_with_pure’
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
   ;; def=Pulse.Lib.WithPure.fsti(41,0-47,15); use=Pulse.Lib.WithPure.fsti(41,0-47,15)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.prop)
      ;; def=Pulse.Lib.WithPure.fsti(43,7-47,15); use=Pulse.Lib.WithPure.fsti(43,7-47,15)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
          (HasType @x2 (Prims.squash @x0)))
         ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(47,13-47,15)
         (or
          label_1
          ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(44,14-44,15)
          (Valid
           ;; def=Pulse.Lib.WithPure.fsti(44,14-44,15); use=Pulse.Lib.WithPure.fsti(44,14-44,15)
           @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.elim_with_pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop)) (__: Prims.squash p). p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(86,11-86,15): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.WithPure.fst(88,2-91,4): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.elim_with_pure] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(83,14-83,15); use=Pulse.Lib.WithPure.fst(83,14-83,15)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(83,14-83,15); use=Pulse.Lib.WithPure.fst(83,14-83,15)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(83,14-83,15); use=Pulse.Lib.WithPure.fst(83,14-83,15)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.elim_with_pure, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop)
;   (v: (_: Prims.squash p -> Pulse.Lib.Core.slprop))
;   (_h2: FStar.Ghost.erased (Prims.squash p))
;   (__: Prims.unit)
;   (__: Prims.squash p).
;   p
; Context: While encoding a query
; @Pulse.Lib.WithPure.fst(91,2-91,4): check_term_with_expected_type
; @Pulse.Lib.WithPure.fst(91,2-91,4): check_return
; @Pulse.Lib.WithPure.fst(91,2-91,4): Tm_Return
; @Pulse.Lib.WithPure.fst(90,2-91,4): check_bind
; @Pulse.Lib.WithPure.fst(90,2-91,4): Tm_Bind
; @Pulse.Lib.WithPure.fst(90,2-91,4): check_bind
; @Pulse.Lib.WithPure.fst(90,2-91,4): Tm_Bind
; @Pulse.Lib.WithPure.fst(89,2-89,22): check_assert
; @Pulse.Lib.WithPure.fst(89,2-89,22): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(88,2-88,24): check_assert
; @Pulse.Lib.WithPure.fst(88,2-88,24): Tm_ProofHintWithBinders
; @Pulse.Lib.WithPure.fst(88,2-91,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.WithPure.elim_with_pure] (...)’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_ee741cbc00a45187f63842197eaf9bcc @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero (Prims.squash @x0)))
       (HasType @x3 Prims.unit)
       (HasType @x4 (Prims.squash @x0)))
      ;; def=Pulse.Lib.WithPure.fst(85,22-85,23); use=Pulse.Lib.WithPure.fst(85,22-85,23)
      (or
       label_1
       ;; def=Pulse.Lib.WithPure.fst(85,22-85,23); use=Pulse.Lib.WithPure.fst(85,22-85,23)
       (Valid
        ;; def=Pulse.Lib.WithPure.fst(85,22-85,23); use=Pulse.Lib.WithPure.fst(85,22-85,23)
        @x0)))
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

; QUERY ID: (Pulse.Lib.WithPure.elim_with_pure, 3)
; STATUS: unsat
