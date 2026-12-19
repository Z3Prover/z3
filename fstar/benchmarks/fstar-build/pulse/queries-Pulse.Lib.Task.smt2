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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Claimed () Term)
; data constructor proxy: Pulse.Lib.Task.Claimed
(declare-fun Pulse.Lib.Task.Claimed@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Done () Term)
; data constructor proxy: Pulse.Lib.Task.Done
(declare-fun Pulse.Lib.Task.Done@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Ready () Term)
; data constructor proxy: Pulse.Lib.Task.Ready
(declare-fun Pulse.Lib.Task.Ready@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.Running () Term)
; data constructor proxy: Pulse.Lib.Task.Running
(declare-fun Pulse.Lib.Task.Running@tok () Term)
; Constructor
(declare-fun Pulse.Lib.Task.task_state () Term)
(declare-fun Pulse.Lib.Task.uu___is_Claimed (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Done (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Ready (Term) Term)
(declare-fun Pulse.Lib.Task.uu___is_Running (Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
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
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Claimed ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 120) (= __@x0 Pulse.Lib.Task.Claimed)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Done ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 118) (= __@x0 Pulse.Lib.Task.Done)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Ready ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 114) (= __@x0 Pulse.Lib.Task.Ready)))
; Discriminator definition
(define-fun is-Pulse.Lib.Task.Running ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 116) (= __@x0 Pulse.Lib.Task.Running)))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 120 (Term_constr_id Pulse.Lib.Task.Claimed))
  :named constructor_distinct_Pulse.Lib.Task.Claimed))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 118 (Term_constr_id Pulse.Lib.Task.Done)) :named constructor_distinct_Pulse.Lib.Task.Done))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 114 (Term_constr_id Pulse.Lib.Task.Ready)) :named constructor_distinct_Pulse.Lib.Task.Ready))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 116 (Term_constr_id Pulse.Lib.Task.Running))
  :named constructor_distinct_Pulse.Lib.Task.Running))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= 108 (Term_constr_id Pulse.Lib.Task.task_state))
  :named constructor_distinct_Pulse.Lib.Task.task_state))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Claimed Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Claimed Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Claimed@tok))
  :named data_typing_intro_Pulse.Lib.Task.Claimed@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Done Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Done Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Done@tok))
  :named data_typing_intro_Pulse.Lib.Task.Done@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Ready Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Ready Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Ready@tok))
  :named data_typing_intro_Pulse.Lib.Task.Ready@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Lib.Task.Running Pulse.Lib.Task.task_state)
    :pattern ((HasTypeFuel @u0 Pulse.Lib.Task.Running Pulse.Lib.Task.task_state))
    :qid data_typing_intro_Pulse.Lib.Task.Running@tok))
  :named data_typing_intro_Pulse.Lib.Task.Running@tok))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Claimed @x0) (BoxBool (is-Pulse.Lib.Task.Claimed @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Claimed @x0))
    :qid disc_equation_Pulse.Lib.Task.Claimed))
  :named disc_equation_Pulse.Lib.Task.Claimed))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Done @x0) (BoxBool (is-Pulse.Lib.Task.Done @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Done @x0))
    :qid disc_equation_Pulse.Lib.Task.Done))
  :named disc_equation_Pulse.Lib.Task.Done))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Ready; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Ready @x0) (BoxBool (is-Pulse.Lib.Task.Ready @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Ready @x0))
    :qid disc_equation_Pulse.Lib.Task.Ready))
  :named disc_equation_Pulse.Lib.Task.Ready))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Running; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Task.uu___is_Running @x0) (BoxBool (is-Pulse.Lib.Task.Running @x0)))
    :pattern ((Pulse.Lib.Task.uu___is_Running @x0))
    :qid disc_equation_Pulse.Lib.Task.Running))
  :named disc_equation_Pulse.Lib.Task.Running))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Claimed@tok Pulse.Lib.Task.Claimed)
  :named equality_tok_Pulse.Lib.Task.Claimed@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Done@tok Pulse.Lib.Task.Done) :named equality_tok_Pulse.Lib.Task.Done@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Ready@tok Pulse.Lib.Task.Ready) :named equality_tok_Pulse.Lib.Task.Ready@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (= Pulse.Lib.Task.Running@tok Pulse.Lib.Task.Running)
  :named equality_tok_Pulse.Lib.Task.Running@tok))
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
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(38,5-38,15); use=Pulse.Lib.Task.fst(38,5-38,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Task.task_state)
     (or
      (is-Pulse.Lib.Task.Ready @x1)
      (is-Pulse.Lib.Task.Running @x1)
      (is-Pulse.Lib.Task.Done @x1)
      (is-Pulse.Lib.Task.Claimed @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Lib.Task.task_state))
    :qid fuel_guarded_inversion_Pulse.Lib.Task.task_state))
  :named fuel_guarded_inversion_Pulse.Lib.Task.task_state))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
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
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.task_state (Tm_type U_zero))
  :named kinding_Pulse.Lib.Task.task_state@tok))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Claimed; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(42,4-42,11); use=Pulse.Lib.Task.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Claimed @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Claimed @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Claimed))
  :named typing_Pulse.Lib.Task.uu___is_Claimed))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Done; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(41,4-41,8); use=Pulse.Lib.Task.fst(41,4-41,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Done @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Done @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Done))
  :named typing_Pulse.Lib.Task.uu___is_Done))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Ready; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(39,4-39,9); use=Pulse.Lib.Task.fst(39,4-39,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Ready @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Ready @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Ready))
  :named typing_Pulse.Lib.Task.uu___is_Ready))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.uu___is_Running; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(40,4-40,11); use=Pulse.Lib.Task.fst(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     (HasType (Pulse.Lib.Task.uu___is_Running @x0) Prims.bool))
    :pattern ((Pulse.Lib.Task.uu___is_Running @x0))
    :qid typing_Pulse.Lib.Task.uu___is_Running))
  :named typing_Pulse.Lib.Task.uu___is_Running))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Claimed@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Claimed@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Done@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Done@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Ready@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Ready@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Lib.Task.task_state; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Ready; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Running; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Done; Namespace Pulse.Lib.Task; Name Pulse.Lib.Task.Claimed; Namespace Pulse.Lib.Task
(assert
 (! (HasType Pulse.Lib.Task.Running@tok Pulse.Lib.Task.task_state)
  :named typing_tok_Pulse.Lib.Task.Running@tok))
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
; Encoding query formula : forall (s: Pulse.Lib.Task.task_state).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.int).
;     (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Ready? s) /\ ~(Running? s) /\ ~(Done? s) /\ ~(Claimed? s) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let v’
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
      (HasType @x0 Pulse.Lib.Task.task_state)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.int))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Task.fst(50,2-54,16)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(50,2-54,16)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(50,2-54,16)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
          (not
           ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Ready @x0)))
          ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
          (not
           ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Running @x0)))
          ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
          (not
           ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Done @x0)))
          ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
          (not
           ;; def=Pulse.Lib.Task.fst(49,7-49,8); use=Pulse.Lib.Task.fst(50,8-50,9)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Claimed @x0))))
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

; QUERY ID: (Pulse.Lib.Task.v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Pulse.Lib.Task.v (Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.preorder_rel @u0 @x1 @x2)
     (Prims.l_and (FStar.Preorder.reflexive @u0 @x1 @x2) (FStar.Preorder.transitive @u0 @x1 @x2)))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.preorder_rel))
  :named defn_equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.reflexive))
  :named defn_equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.transitive))
  :named defn_equation_FStar.Preorder.transitive))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(31,2-31,33); use=FStar.Preorder.fst(31,2-31,33)
     (and
      ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
      (Valid
       ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
       (FStar.Preorder.reflexive @u0 @x1 @x2))
      ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
      (Valid
       ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
       (FStar.Preorder.transitive @u0 @x1 @x2))))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.Preorder.preorder_rel))
  :named equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.reflexive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.Preorder.reflexive.1)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.reflexive))
  :named equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.transitive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.Preorder.transitive.1)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.transitive))
  :named equation_FStar.Preorder.transitive))
; Equation for Pulse.Lib.Task.v
;;; Fact-ids: Name Pulse.Lib.Task.v; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,4-49,5); use=Pulse.Lib.Task.fst(49,4-49,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Task.v @x0)
     (let ((@lb1 @x0))
      (ite
       (is-Pulse.Lib.Task.Ready @lb1)
       (BoxInt 0)
       (ite
        (is-Pulse.Lib.Task.Running @lb1)
        (BoxInt 1)
        (ite
         (is-Pulse.Lib.Task.Done @lb1)
         (BoxInt 2)
         (ite (is-Pulse.Lib.Task.Claimed @lb1) (BoxInt 3) Tm_unit))))))
    :pattern ((Pulse.Lib.Task.v @x0))
    :qid equation_Pulse.Lib.Task.v))
  :named equation_Pulse.Lib.Task.v))
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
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
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.Preorder.preorder_rel))
  :named typing_FStar.Preorder.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.reflexive))
  :named typing_FStar.Preorder.reflexive))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
; free var typing
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.transitive))
  :named typing_FStar.Preorder.transitive))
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
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.v; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,4-49,5); use=Pulse.Lib.Task.fst(49,4-49,5)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.Lib.Task.task_state) (HasType (Pulse.Lib.Task.v @x0) Prims.int))
    :pattern ((Pulse.Lib.Task.v @x0))
    :qid typing_Pulse.Lib.Task.v))
  :named typing_Pulse.Lib.Task.v))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
(push) ;; push{1
(declare-fun label_1 () Bool)
; x: task_state -> y: task_state -> prop
(declare-fun Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 () Term)
; kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 (Tm_type U_zero))
  :named kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
    :qid Pulse.Lib.Task_pre_typing_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
  :named Pulse.Lib.Task_pre_typing_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
; interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
     (and
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Pulse.Lib.Task.task_state) (HasType @x2 Pulse.Lib.Task.task_state))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Task.task_state) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
(declare-fun Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f () Term)
; typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
  :named typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
; interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,44-56,60); use=Pulse.Lib.Task.fst(56,44-56,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1)
     (Prims.b2t (Prims.op_LessThanOrEqual (Pulse.Lib.Task.v @x0) (Pulse.Lib.Task.v @x1))))
    :pattern ((ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1))
    :qid interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
  :named interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
; Encoding query formula : FStar.Preorder.preorder_rel (fun x y -> Pulse.Lib.Task.v x <= Pulse.Lib.Task.v y)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let p_st’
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
   ;; def=FStar.Preorder.fst(33,40-33,56); use=Pulse.Lib.Task.fst(56,44-56,60)
   (or
    label_1
    ;; def=FStar.Preorder.fst(33,40-33,56); use=Pulse.Lib.Task.fst(56,44-56,60)
    (Valid
     ;; def=FStar.Preorder.fst(33,40-33,56); use=Pulse.Lib.Task.fst(56,44-56,60)
     (FStar.Preorder.preorder_rel
      U_zero
      Pulse.Lib.Task.task_state
      Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))))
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

; QUERY ID: (Pulse.Lib.Task.p_st, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun Pulse.Lib.Task.p_st (Dummy_sort) Term)
(declare-fun Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f () Term)
; x: task_state -> y: task_state -> prop
(declare-fun Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 () Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
; interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
     (and
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Pulse.Lib.Task.task_state) (HasType @x2 Pulse.Lib.Task.task_state))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Task.fst(49,11-49,21); use=Pulse.Lib.Task.fst(56,37-56,57)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Task.task_state) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
    :qid Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
  :named Pulse.Lib.Task_interpretation_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Equation for FStar.Preorder.preorder
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.preorder @u0 @x1) (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid equation_FStar.Preorder.preorder))
  :named equation_FStar.Preorder.preorder))
; Equation for Pulse.Lib.Task.p_st
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
     (Pulse.Lib.Task.p_st @u0)
     Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f)
    :pattern
     (;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
      (Pulse.Lib.Task.p_st @u0))
    :qid equation_Pulse.Lib.Task.p_st))
  :named equation_Pulse.Lib.Task.p_st))
; haseq for Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Preorder.relation @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))))
    :qid haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
; interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,44-56,60); use=Pulse.Lib.Task.fst(56,44-56,60)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1)
     (Prims.b2t (Prims.op_LessThanOrEqual (Pulse.Lib.Task.v @x0) (Pulse.Lib.Task.v @x1))))
    :pattern ((ApplyTT (ApplyTT Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f @x0) @x1))
    :qid interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
  :named interpretation_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
; kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! (HasType Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13 (Tm_type U_zero))
  :named kinding_Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Preorder.relation @u2 @x3))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
      (Valid
       ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
       (FStar.Preorder.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
; refinement kinding
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid typing_FStar.Preorder.preorder))
  :named typing_FStar.Preorder.preorder))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(56,4-56,8); use=Pulse.Lib.Task.fst(56,4-56,8)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Task.p_st @u0) (FStar.Preorder.preorder U_zero Pulse.Lib.Task.task_state))
    :pattern ((Pulse.Lib.Task.p_st @u0))
    :qid typing_Pulse.Lib.Task.p_st))
  :named typing_Pulse.Lib.Task.p_st))
; typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f
;;; Fact-ids: Name Pulse.Lib.Task.p_st; Namespace Pulse.Lib.Task
(assert
 (! (HasType Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f Tm_arrow_0f1b8a0cdc801729e7f2bb0da1b1bb13)
  :named typing_Tm_abs_dbc4b42cc17eb656ec96bdc8baab7d3f))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (v0: Pulse.Lib.Task.task_state) (v1: Pulse.Lib.Task.task_state).
;     (match v0, v1 with
;       | Pulse.Lib.Task.Ready, Pulse.Lib.Task.Claimed -> Prims.l_False
;       | x, y -> Pulse.Lib.Task.p_st x y) ==>
;     Pulse.Lib.Task.p_st v0 v1) /\
; (forall (x: Pulse.Lib.Task.task_state) (z: Pulse.Lib.Task.task_state).
;     (match x, z with
;       | Pulse.Lib.Task.Ready, Pulse.Lib.Task.Claimed -> Prims.l_False
;       | x, y -> Pulse.Lib.Task.p_st x y) ==>
;     (forall (y: Pulse.Lib.Task.task_state).
;         Pulse.Lib.Task.p_st x y /\ Pulse.Lib.Task.p_st y z ==>
;         (match x, y with
;           | Pulse.Lib.Task.Ready, Pulse.Lib.Task.Claimed -> Prims.l_False
;           | x, y -> Pulse.Lib.Task.p_st x y)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let anchor_rel’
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
   ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-102,81); use=Pulse.Lib.Task.fst(60,4-62,22)
   (and
    ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-101,45); use=Pulse.Lib.Task.fst(60,4-62,22)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Pulse.Lib.Task.task_state)
        (HasType @x1 Pulse.Lib.Task.task_state)
        (let
          ((@lb2
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             Pulse.Lib.Task.task_state
             Pulse.Lib.Task.task_state
             @x0
             @x1)))
         (ite
          (and
           (is-Pulse.Lib.Task.Ready (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
           (is-Pulse.Lib.Task.Claimed (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
          ;; def=Pulse.Lib.Task.fst(61,24-61,29); use=Pulse.Lib.Task.fst(61,24-61,29)
          false
          ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
          (Valid
           ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
           (ApplyTT
            (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
            (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))))
       ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.Task.fst(60,4-62,22)
       (or
        label_1
        ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.Task.fst(60,4-62,22)
        (Valid
         ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.Task.fst(60,4-62,22)
         (ApplyTT (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) @x0) @x1))))
      :qid @query))
    ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,4-102,81); use=Pulse.Lib.Task.fst(60,4-62,22)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Pulse.Lib.Task.task_state)
        (HasType @x1 Pulse.Lib.Task.task_state)
        (let
          ((@lb2
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             Pulse.Lib.Task.task_state
             Pulse.Lib.Task.task_state
             @x0
             @x1)))
         (ite
          (and
           (is-Pulse.Lib.Task.Ready (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
           (is-Pulse.Lib.Task.Claimed (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
          ;; def=Pulse.Lib.Task.fst(61,24-61,29); use=Pulse.Lib.Task.fst(61,24-61,29)
          false
          ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
          (Valid
           ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
           (ApplyTT
            (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
            (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))))
       ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,36-102,80); use=Pulse.Lib.Task.fst(60,4-62,22)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Pulse.Lib.Task.task_state)
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.Task.fst(60,4-62,22)
           (Valid
            ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.Task.fst(60,4-62,22)
            (ApplyTT (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) @x0) @x2))
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.Task.fst(60,4-62,22)
           (Valid
            ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.Task.fst(60,4-62,22)
            (ApplyTT (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) @x2) @x1)))
          (let
            ((@lb3
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               Pulse.Lib.Task.task_state
               Pulse.Lib.Task.task_state
               @x0
               @x2)))
           (ite
            (and
             (is-Pulse.Lib.Task.Ready (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
             (is-Pulse.Lib.Task.Claimed (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
            label_2
            ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
            (or
             label_3
             ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
             (Valid
              ;; def=Pulse.Lib.Task.fst(62,14-62,22); use=Pulse.Lib.Task.fst(62,14-62,22)
              (ApplyTT
               (ApplyTT
                (Pulse.Lib.Task.p_st Dummy_value)
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
               (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))))))
         :qid @query.2)))
      :qid @query.1))))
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

; QUERY ID: (Pulse.Lib.Task.anchor_rel, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_False () Term)
(declare-fun Pulse.Lib.FractionalAnchoredPreorder.anchor_rel (Universe Term Term) Term)
(declare-fun Pulse.Lib.Task.anchor_rel (Dummy_sort) Term)
(declare-fun Tm_refine_459b1f1086a7961ef2d519a19216b700 (Universe Term Term) Term)
; Equation for Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14); use=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2)
     (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2))
    :qid equation_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
  :named equation_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
; Equation for Pulse.Lib.Task.anchor_rel
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(58,4-58,14); use=Pulse.Lib.Task.fst(58,4-58,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          Pulse.Lib.Task.task_state
          Pulse.Lib.Task.task_state
          @x0
          @x1)))
      (ite
       (and
        (is-Pulse.Lib.Task.Ready (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (is-Pulse.Lib.Task.Claimed (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
       Prims.l_False
       (ApplyTT
        (ApplyTT (Pulse.Lib.Task.p_st Dummy_value) (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))))
    :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x1))
    :qid equation_Pulse.Lib.Task.anchor_rel))
  :named equation_Pulse.Lib.Task.anchor_rel))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
; haseq for Tm_refine_459b1f1086a7961ef2d519a19216b700
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2))))
    :qid haseqTm_refine_459b1f1086a7961ef2d519a19216b700))
  :named haseqTm_refine_459b1f1086a7961ef2d519a19216b700))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-101,45); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,4-101,45)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32)
          (Valid
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,19-101,32)
           (ApplyTT (ApplyTT @x1 @x5) @x6)))
         ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44)
         (Valid
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44); use=Pulse.Lib.FractionalAnchoredPreorder.fst(101,37-101,44)
          (ApplyTT (ApplyTT @x4 @x5) @x6)))
        :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.1))
      ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,4-102,81); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,4-102,81)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30)
          (Valid
           ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,17-102,30)
           (ApplyTT (ApplyTT @x1 @x5) @x6)))
         ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,36-102,80); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,36-102,80)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x3)
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52)
             (Valid
              ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,47-102,52)
              (ApplyTT (ApplyTT @x4 @x5) @x7))
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61)
             (Valid
              ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,56-102,61)
              (ApplyTT (ApplyTT @x4 @x7) @x6)))
            ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79)
            (Valid
             ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79); use=Pulse.Lib.FractionalAnchoredPreorder.fst(102,66-102,79)
             (ApplyTT (ApplyTT @x1 @x5) @x7)))
           :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.3)))
        :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700.2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700))
  :named refinement_interpretation_Tm_refine_459b1f1086a7961ef2d519a19216b700))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3); use=Pulse.Lib.FractionalAnchoredPreorder.fst(100,2-103,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_459b1f1086a7961ef2d519a19216b700 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_459b1f1086a7961ef2d519a19216b700))
  :named refinement_kinding_Tm_refine_459b1f1086a7961ef2d519a19216b700))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name Pulse.Lib.FractionalAnchoredPreorder.anchor_rel; Namespace Pulse.Lib.FractionalAnchoredPreorder
(assert
 (! ;; def=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14); use=Pulse.Lib.FractionalAnchoredPreorder.fst(99,4-99,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.FractionalAnchoredPreorder.anchor_rel @u0 @x1 @x2))
    :qid typing_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
  :named typing_Pulse.Lib.FractionalAnchoredPreorder.anchor_rel))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(58,4-58,14); use=Pulse.Lib.Task.fst(58,4-58,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.Task.anchor_rel @u0)
     (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel
      U_zero
      Pulse.Lib.Task.task_state
      (Pulse.Lib.Task.p_st Dummy_value)))
    :pattern ((Pulse.Lib.Task.anchor_rel @u0))
    :qid typing_Pulse.Lib.Task.anchor_rel))
  :named typing_Pulse.Lib.Task.anchor_rel))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Pulse.Lib.Task.task_state).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). Pulse.Lib.Task.anchor_rel x x ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Task.anchor_rel Pulse.Lib.Task.Ready Pulse.Lib.Task.Ready ==>
;         (forall (pure_result: Prims.unit).
;             Pulse.Lib.Task.anchor_rel Pulse.Lib.Task.Running Pulse.Lib.Task.Running ==>
;             (forall (pure_result: Prims.unit).
;                 Pulse.Lib.Task.anchor_rel Pulse.Lib.Task.Done Pulse.Lib.Task.Done ==>
;                 (forall (pure_result: Prims.unit).
;                     Pulse.Lib.Task.anchor_rel Pulse.Lib.Task.Claimed Pulse.Lib.Task.Claimed ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let anchor_rel_refl’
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
      (HasType @x0 Pulse.Lib.Task.task_state)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Task.fst(67,2-70,42)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(67,2-70,42)
              (or
               label_2
               ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(67,2-70,42)
               (Valid
                ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(67,2-70,42)
                (ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x0))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(67,2-70,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(67,2-70,42)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(67,2-70,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(67,2-70,42)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Task.fst(67,2-67,13)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=Pulse.Lib.Task.fst(67,14-67,38); use=Pulse.Lib.Task.fst(67,2-67,13)
             (Valid
              ;; def=Pulse.Lib.Task.fst(67,14-67,38); use=Pulse.Lib.Task.fst(67,2-67,13)
              (ApplyTT
               (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) Pulse.Lib.Task.Ready@tok)
               Pulse.Lib.Task.Ready@tok)))
            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Task.fst(68,2-68,13)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.unit)
                ;; def=Pulse.Lib.Task.fst(68,14-68,42); use=Pulse.Lib.Task.fst(68,2-68,13)
                (Valid
                 ;; def=Pulse.Lib.Task.fst(68,14-68,42); use=Pulse.Lib.Task.fst(68,2-68,13)
                 (ApplyTT
                  (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) Pulse.Lib.Task.Running@tok)
                  Pulse.Lib.Task.Running@tok)))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Task.fst(69,2-69,13)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.unit)
                   ;; def=Pulse.Lib.Task.fst(69,14-69,36); use=Pulse.Lib.Task.fst(69,2-69,13)
                   (Valid
                    ;; def=Pulse.Lib.Task.fst(69,14-69,36); use=Pulse.Lib.Task.fst(69,2-69,13)
                    (ApplyTT
                     (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) Pulse.Lib.Task.Done@tok)
                     Pulse.Lib.Task.Done@tok)))
                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Task.fst(70,2-70,13)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.unit)
                      ;; def=Pulse.Lib.Task.fst(70,14-70,42); use=Pulse.Lib.Task.fst(70,2-70,13)
                      (Valid
                       ;; def=Pulse.Lib.Task.fst(70,14-70,42); use=Pulse.Lib.Task.fst(70,2-70,13)
                       (ApplyTT
                        (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) Pulse.Lib.Task.Claimed@tok)
                        Pulse.Lib.Task.Claimed@tok)))
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(70,2-70,13)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Task.fst(70,2-70,13)
                      (ApplyTT @x1 @x5)))
                    :qid @query.6)))
                 :qid @query.5)))
              :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.Task.anchor_rel_refl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.AnchoredReference.ref (Term Term Term) Term)
; Lemma: Pulse.Lib.Task.anchor_rel_refl
;;; Fact-ids: Name Pulse.Lib.Task.anchor_rel_refl; Namespace Pulse.Lib.Task
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Task.task_state)
     ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(65,8-65,24)
     (Valid
      ;; def=Pulse.Lib.Task.fst(65,8-65,24); use=Pulse.Lib.Task.fst(65,8-65,24)
      (ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x0)))
    :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Task.anchor_rel Dummy_value) @x0) @x0))
    :qid lemma_Pulse.Lib.Task.anchor_rel_refl))
  :named lemma_Pulse.Lib.Task.anchor_rel_refl))
; free var typing
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.ref; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(28,4-28,7); use=Pulse.Lib.AnchoredReference.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1)))
     (HasType (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
    :qid typing_Pulse.Lib.AnchoredReference.ref))
  :named typing_Pulse.Lib.AnchoredReference.ref))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (g_state:
;   Pulse.Lib.AnchoredReference.ref Pulse.Lib.Task.task_state
;     Pulse.Lib.Task.p_st
;     Pulse.Lib.Task.anchor_rel)
;   (st: Pulse.Lib.Task.task_state).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Pulse.Lib.Core.slprop).
;     (forall (x: Pulse.Lib.Core.slprop). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Ready? st) /\ ~(Running? st) /\ ~(Done? st) /\ ~(Claimed? st) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let state_res’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType
        @x2
        (Pulse.Lib.AnchoredReference.ref
         Pulse.Lib.Task.task_state
         (Pulse.Lib.Task.p_st Dummy_value)
         (Pulse.Lib.Task.anchor_rel Dummy_value)))
       (HasType @x3 Pulse.Lib.Task.task_state))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Task.fst(78,2-82,42)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(78,2-82,42)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(78,2-82,42)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
          (not
           ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Ready @x3)))
          ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
          (not
           ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Running @x3)))
          ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
          (not
           ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Done @x3)))
          ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
          (not
           ;; def=Pulse.Lib.Task.fst(76,3-76,5); use=Pulse.Lib.Task.fst(78,8-78,10)
           (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Claimed @x3))))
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

; QUERY ID: (Pulse.Lib.Task.state_res, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Pulse.Lib.AnchoredReference.anchored (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Loc.process_of (Term) Term)
(declare-fun Pulse.Lib.Loc.process_of@tok () Term)
(declare-fun Pulse.Lib.Send.is_send (Term) Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Pulse.Lib.Task.state_res (Term Term Term Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; _: loc_id -> loc_id
(declare-fun Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 () Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
(declare-fun Tm_refine_f8054487d11620960cfe08a12ee2a7a5 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Loc.process_of@tok))
  :named @kick_partial_app_b3742536a795040da18ba7fd36b7390d))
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
; interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,17-22,33); use=Pulse.Lib.Loc.fsti(22,17-22,33)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62)
     (and
      ;; def=Pulse.Lib.Loc.fsti(22,17-22,33); use=Pulse.Lib.Loc.fsti(22,17-22,33)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Pulse.Lib.Loc.loc_id)
         (HasType (ApplyTT @x0 @x1) Pulse.Lib.Loc.loc_id))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
    :qid Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
  :named Pulse.Lib.Loc_interpretation_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
; interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1))
     (and
      ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x2) @x1))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
     (and
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 Pulse.Lib.Loc.loc_id)
          (HasType @x4 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x3)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.on @x3 @x2)
           (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x4 @x2))))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Pulse.Lib.Loc.loc_id) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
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
; Equation for Pulse.Lib.Send.is_send
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(169,4-169,11); use=Pulse.Lib.Send.fsti(169,4-169,11)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.is_send @x0)
     (Pulse.Lib.Send.is_send_across Pulse.Lib.Loc.loc_id Pulse.Lib.Loc.process_of@tok @x0))
    :pattern ((Pulse.Lib.Send.is_send @x0))
    :qid equation_Pulse.Lib.Send.is_send))
  :named equation_Pulse.Lib.Send.is_send))
; Equation for Pulse.Lib.Send.is_send_across
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Send.is_send_across))
  :named equation_Pulse.Lib.Send.is_send_across))
; Equation for Pulse.Lib.Task.state_res
;;; Fact-ids: Name Pulse.Lib.Task.state_res; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(72,4-72,13); use=Pulse.Lib.Task.fst(72,4-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite
       (is-Pulse.Lib.Task.Ready @lb4)
       @x0
       (ite
        (is-Pulse.Lib.Task.Running @lb4)
        (Pulse.Lib.Core.emp Dummy_value)
        (ite
         (is-Pulse.Lib.Task.Done @lb4)
         @x1
         (ite
          (is-Pulse.Lib.Task.Claimed @lb4)
          (Pulse.Lib.AnchoredReference.anchored
           Pulse.Lib.Task.task_state
           (Pulse.Lib.Task.p_st Dummy_value)
           (Pulse.Lib.Task.anchor_rel Dummy_value)
           @x2
           Pulse.Lib.Task.Claimed@tok)
          Tm_unit))))))
    :pattern ((Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Task.state_res))
  :named equation_Pulse.Lib.Task.state_res))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Loc.process_of@tok Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
     ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x1) (Pulse.Lib.Loc.process_of @x1))
       :pattern ((Pulse.Lib.Loc.process_of @x1))
       :qid function_token_typing_Pulse.Lib.Loc.process_of.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Loc.process_of@tok))
    :qid function_token_typing_Pulse.Lib.Loc.process_of))
  :named function_token_typing_Pulse.Lib.Loc.process_of))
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
; haseq for Tm_refine_f8054487d11620960cfe08a12ee2a7a5
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1))))
    :qid haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
; interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0) (Pulse.Lib.Core.on @x1 @x2))
    :pattern ((ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62 (Tm_type U_zero))
  :named kinding_Tm_arrow_2b9e07e371c628cc492fc1fdf2a5bb62))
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
; kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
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
; Lemma: Pulse.Lib.Loc.process_of_idem
;;; Fact-ids: Name Pulse.Lib.Loc.process_of_idem; Namespace Pulse.Lib.Loc
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     ;; def=Pulse.Lib.Loc.fsti(23,39-23,82); use=Pulse.Lib.Loc.fsti(23,39-23,82)
     (= (Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x0)) (Pulse.Lib.Loc.process_of @x0)))
    :pattern ((Pulse.Lib.Loc.process_of (Pulse.Lib.Loc.process_of @x0)))
    :qid lemma_Pulse.Lib.Loc.process_of_idem))
  :named lemma_Pulse.Lib.Loc.process_of_idem))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (= (ApplyTT @x2 @x3) (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Loc.process_of@tok @x0) (Pulse.Lib.Loc.process_of @x0))
    :pattern ((ApplyTT Pulse.Lib.Loc.process_of@tok @x0))
    :qid token_correspondence_Pulse.Lib.Loc.process_of))
  :named token_correspondence_Pulse.Lib.Loc.process_of))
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
;;; Fact-ids: Name Pulse.Lib.AnchoredReference.anchored; Namespace Pulse.Lib.AnchoredReference
(assert
 (! ;; def=Pulse.Lib.AnchoredReference.fsti(53,4-53,12); use=Pulse.Lib.AnchoredReference.fsti(53,4-53,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.FractionalAnchoredPreorder.anchor_rel U_zero @x0 @x1))
      (HasType @x3 (Pulse.Lib.AnchoredReference.ref @x0 @x1 @x2))
      (HasType @x4 @x0))
     (HasType
      (Pulse.Lib.AnchoredReference.anchored @x0 @x1 @x2 @x3 @x4)
      Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :pattern ((Pulse.Lib.AnchoredReference.anchored @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.AnchoredReference.anchored))
  :named typing_Pulse.Lib.AnchoredReference.anchored))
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
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.process_of; Namespace Pulse.Lib.Loc
(assert
 (! ;; def=Pulse.Lib.Loc.fsti(22,4-22,14); use=Pulse.Lib.Loc.fsti(22,4-22,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Loc.loc_id)
     (HasType (Pulse.Lib.Loc.process_of @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((Pulse.Lib.Loc.process_of @x0))
    :qid typing_Pulse.Lib.Loc.process_of))
  :named typing_Pulse.Lib.Loc.process_of))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.is_send; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(169,4-169,11); use=Pulse.Lib.Send.fsti(169,4-169,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType
      (Pulse.Lib.Send.is_send @x0)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.is_send @x0))
    :qid typing_Pulse.Lib.Send.is_send))
  :named typing_Pulse.Lib.Send.is_send))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Send.is_send_across))
  :named typing_Pulse.Lib.Send.is_send_across))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Task.state_res; Namespace Pulse.Lib.Task
(assert
 (! ;; def=Pulse.Lib.Task.fst(72,4-72,13); use=Pulse.Lib.Task.fst(72,4-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType
       @x2
       (Pulse.Lib.AnchoredReference.ref
        Pulse.Lib.Task.task_state
        (Pulse.Lib.Task.p_st Dummy_value)
        (Pulse.Lib.Task.anchor_rel Dummy_value)))
      (HasType @x3 Pulse.Lib.Task.task_state))
     (HasType (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Task.state_res))
  :named typing_Pulse.Lib.Task.state_res))
; typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1))
    :qid typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
(push) ;; push{1
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9c506cf0c3c802ea432a612dbb14622d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Task.fst(87,13-87,53)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_kinding_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Task.fst(87,13-87,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Task.fst(87,13-87,53)
      (= (Pulse.Lib.Loc.process_of @x2) (Pulse.Lib.Loc.process_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x2)))
    :qid refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named refinement_interpretation_Tm_refine_9c506cf0c3c802ea432a612dbb14622d))
; haseq for Tm_refine_9c506cf0c3c802ea432a612dbb14622d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Task.fst(87,13-87,53)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x0))))
    :qid haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))
  :named haseqTm_refine_9c506cf0c3c802ea432a612dbb14622d))



; Encoding query formula : forall (pre: Pulse.Lib.Core.slprop)
;   (post: Pulse.Lib.Core.slprop)
;   (g_state:
;   Pulse.Lib.AnchoredReference.ref Pulse.Lib.Task.task_state
;     Pulse.Lib.Task.p_st
;     Pulse.Lib.Task.anchor_rel)
;   (st: Pulse.Lib.Task.task_state)
;   (_: Pulse.Lib.Send.is_send pre)
;   (_: Pulse.Lib.Send.is_send post).
;   (* - Could not prove post-condition *)
;   forall (k:
;     Prims.pure_post (Pulse.Lib.Send.is_send (Pulse.Lib.Task.state_res pre post g_state st))).
;     (forall (x: Pulse.Lib.Send.is_send (Pulse.Lib.Task.state_res pre post g_state st)).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Ready? st) /\ ~(Running? st) /\ ~(Done? st) /\ ~(Claimed? st) ==> Prims.l_False) /\
;     (st == Pulse.Lib.Task.Ready ==>
;       (forall (l: Pulse.Lib.Loc.loc_id)
;           (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;           pre == Pulse.Lib.Task.state_res pre post g_state st /\
;           (forall (_: Prims.unit). pre == Pulse.Lib.Task.state_res pre post g_state st))) /\
;     (~(Ready? st) ==>
;       (st == Pulse.Lib.Task.Running ==>
;         (forall (l: Pulse.Lib.Loc.loc_id)
;             (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;             Pulse.Lib.Core.emp == Pulse.Lib.Task.state_res pre post g_state st /\
;             (forall (_: Prims.unit).
;                 Pulse.Lib.Core.emp == Pulse.Lib.Task.state_res pre post g_state st))) /\
;       (~(Running? st) ==>
;         (st == Pulse.Lib.Task.Done ==>
;           (forall (l: Pulse.Lib.Loc.loc_id)
;               (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;               post == Pulse.Lib.Task.state_res pre post g_state st /\
;               (forall (_: Prims.unit). post == Pulse.Lib.Task.state_res pre post g_state st))) /\
;         (~(Done? st) ==>
;           st == Pulse.Lib.Task.Claimed ==>
;           (forall (l: Pulse.Lib.Loc.loc_id)
;               (l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Loc.process_of l == Pulse.Lib.Loc.process_of l'}).
;               Pulse.Lib.AnchoredReference.anchored g_state Pulse.Lib.Task.Claimed ==
;               Pulse.Lib.Task.state_res pre post g_state st /\
;               (forall (_: Prims.unit).
;                   Pulse.Lib.AnchoredReference.anchored g_state Pulse.Lib.Task.Claimed ==
;                   Pulse.Lib.Task.state_res pre post g_state st)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_send_state_res’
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
       (HasType @x0 Pulse.Lib.Core.slprop)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType
        @x2
        (Pulse.Lib.AnchoredReference.ref
         Pulse.Lib.Task.task_state
         (Pulse.Lib.Task.p_st Dummy_value)
         (Pulse.Lib.Task.anchor_rel Dummy_value)))
       (HasType @x3 Pulse.Lib.Task.task_state)
       (HasType @x4 (Pulse.Lib.Send.is_send @x0))
       (HasType @x5 (Pulse.Lib.Send.is_send @x1)))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Prims.pure_post
            (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))
            (Pulse.Lib.Send.is_send (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Task.fst(86,2-90,81)
          (forall ((@x7 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(86,2-90,81)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Task.fst(86,2-90,81)
             (ApplyTT @x6 @x7))
            :pattern ((ApplyTT @x6 @x7))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Task.fst(86,2-90,81)
         (and
          (implies
           ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
           (and
            ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
            (not
             ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
             (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Ready @x3)))
            ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
            (not
             ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
             (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Running @x3)))
            ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
            (not
             ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
             (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Done @x3)))
            ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
            (not
             ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
             (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Claimed @x3))))
           label_1)
          (implies
           ;; def=Pulse.Lib.Task.fst(84,44-87,9); use=Pulse.Lib.Task.fst(86,8-87,9)
           (= @x3 Pulse.Lib.Task.Ready@tok)
           ;; def=Pulse.Lib.Task.fst(87,13-87,53); use=Pulse.Lib.Task.fst(87,13-87,53)
           (forall ((@x7 Term) (@x8 Term))
            (! (implies
              (and
               (HasType @x7 Pulse.Lib.Loc.loc_id)
               (HasType @x8 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x7)))
              ;; def=Pulse.Lib.Task.fst(87,13-87,53); use=Pulse.Lib.Task.fst(87,13-87,53)
              (and
               ;; def=Pulse.Lib.Task.fst(84,27-85,43); use=Pulse.Lib.Task.fst(87,13-87,53)
               (or
                label_2
                ;; def=Pulse.Lib.Task.fst(84,27-85,43); use=Pulse.Lib.Task.fst(87,13-87,53)
                (= @x0 (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)))
               ;; def=Pulse.Lib.Task.fst(87,13-87,53); use=Pulse.Lib.Task.fst(87,13-87,53)
               (forall ((@x9 Term))
                (! (implies
                  (HasType @x9 Prims.unit)
                  ;; def=Pulse.Lib.Task.fst(84,27-85,43); use=Pulse.Lib.Task.fst(87,13-87,53)
                  (or
                   label_3
                   ;; def=Pulse.Lib.Task.fst(84,27-85,43); use=Pulse.Lib.Task.fst(87,13-87,53)
                   (= @x0 (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))))
                 :qid @query.4))))
             :qid @query.3)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Task.fst(86,2-90,81)
           (not
            ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
            (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Ready @x3)))
           ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Task.fst(86,2-90,81)
           (and
            (implies
             ;; def=Pulse.Lib.Task.fst(84,44-88,11); use=Pulse.Lib.Task.fst(86,8-88,11)
             (= @x3 Pulse.Lib.Task.Running@tok)
             ;; def=Pulse.Lib.Task.fst(88,15-88,55); use=Pulse.Lib.Task.fst(88,15-88,55)
             (forall ((@x7 Term) (@x8 Term))
              (! (implies
                (and
                 (HasType @x7 Pulse.Lib.Loc.loc_id)
                 (HasType @x8 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x7)))
                ;; def=Pulse.Lib.Task.fst(88,15-88,55); use=Pulse.Lib.Task.fst(88,15-88,55)
                (and
                 ;; def=Pulse.Lib.Task.fst(85,12-88,54); use=Pulse.Lib.Task.fst(88,15-88,55)
                 (or
                  label_4
                  ;; def=Pulse.Lib.Task.fst(85,12-88,54); use=Pulse.Lib.Task.fst(88,15-88,55)
                  (= (Pulse.Lib.Core.emp Dummy_value) (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)))
                 ;; def=Pulse.Lib.Task.fst(88,15-88,55); use=Pulse.Lib.Task.fst(88,15-88,55)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 Prims.unit)
                    ;; def=Pulse.Lib.Task.fst(85,12-88,54); use=Pulse.Lib.Task.fst(88,15-88,55)
                    (or
                     label_5
                     ;; def=Pulse.Lib.Task.fst(85,12-88,54); use=Pulse.Lib.Task.fst(88,15-88,55)
                     (= (Pulse.Lib.Core.emp Dummy_value) (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))))
                   :qid @query.6))))
               :qid @query.5)))
            (implies
             ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Task.fst(86,2-90,81)
             (not
              ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
              (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Running @x3)))
             ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Task.fst(86,2-90,81)
             (and
              (implies
               ;; def=Pulse.Lib.Task.fst(84,44-89,8); use=Pulse.Lib.Task.fst(86,8-89,8)
               (= @x3 Pulse.Lib.Task.Done@tok)
               ;; def=Pulse.Lib.Task.fst(89,12-89,53); use=Pulse.Lib.Task.fst(89,12-89,53)
               (forall ((@x7 Term) (@x8 Term))
                (! (implies
                  (and
                   (HasType @x7 Pulse.Lib.Loc.loc_id)
                   (HasType @x8 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x7)))
                  ;; def=Pulse.Lib.Task.fst(89,12-89,53); use=Pulse.Lib.Task.fst(89,12-89,53)
                  (and
                   ;; def=Pulse.Lib.Task.fst(84,31-85,43); use=Pulse.Lib.Task.fst(89,12-89,53)
                   (or
                    label_6
                    ;; def=Pulse.Lib.Task.fst(84,31-85,43); use=Pulse.Lib.Task.fst(89,12-89,53)
                    (= @x1 (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)))
                   ;; def=Pulse.Lib.Task.fst(89,12-89,53); use=Pulse.Lib.Task.fst(89,12-89,53)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 Prims.unit)
                      ;; def=Pulse.Lib.Task.fst(84,31-85,43); use=Pulse.Lib.Task.fst(89,12-89,53)
                      (or
                       label_7
                       ;; def=Pulse.Lib.Task.fst(84,31-85,43); use=Pulse.Lib.Task.fst(89,12-89,53)
                       (= @x1 (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))))
                     :qid @query.8))))
                 :qid @query.7)))
              (implies
               ;; def=Prims.fst(355,18-355,39); use=Pulse.Lib.Task.fst(86,2-90,81)
               (and
                ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Task.fst(86,2-90,81)
                (not
                 ;; def=Pulse.Lib.Task.fst(84,44-84,46); use=Pulse.Lib.Task.fst(86,8-86,10)
                 (BoxBool_proj_0 (Pulse.Lib.Task.uu___is_Done @x3)))
                ;; def=Pulse.Lib.Task.fst(84,44-90,11); use=Pulse.Lib.Task.fst(86,8-90,11)
                (= @x3 Pulse.Lib.Task.Claimed@tok))
               ;; def=Pulse.Lib.Task.fst(90,15-90,81); use=Pulse.Lib.Task.fst(90,15-90,81)
               (forall ((@x7 Term) (@x8 Term))
                (! (implies
                  (and
                   (HasType @x7 Pulse.Lib.Loc.loc_id)
                   (HasType @x8 (Tm_refine_9c506cf0c3c802ea432a612dbb14622d @x7)))
                  ;; def=Pulse.Lib.Task.fst(90,15-90,81); use=Pulse.Lib.Task.fst(90,15-90,81)
                  (and
                   ;; def=Pulse.Lib.Task.fst(85,12-90,80); use=Pulse.Lib.Task.fst(90,15-90,81)
                   (or
                    label_8
                    ;; def=Pulse.Lib.Task.fst(85,12-90,80); use=Pulse.Lib.Task.fst(90,15-90,81)
                    (=
                     (Pulse.Lib.AnchoredReference.anchored
                      Pulse.Lib.Task.task_state
                      (Pulse.Lib.Task.p_st Dummy_value)
                      (Pulse.Lib.Task.anchor_rel Dummy_value)
                      @x2
                      Pulse.Lib.Task.Claimed@tok)
                     (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3)))
                   ;; def=Pulse.Lib.Task.fst(90,15-90,81); use=Pulse.Lib.Task.fst(90,15-90,81)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 Prims.unit)
                      ;; def=Pulse.Lib.Task.fst(85,12-90,80); use=Pulse.Lib.Task.fst(90,15-90,81)
                      (or
                       label_9
                       ;; def=Pulse.Lib.Task.fst(85,12-90,80); use=Pulse.Lib.Task.fst(90,15-90,81)
                       (=
                        (Pulse.Lib.AnchoredReference.anchored
                         Pulse.Lib.Task.task_state
                         (Pulse.Lib.Task.p_st Dummy_value)
                         (Pulse.Lib.Task.anchor_rel Dummy_value)
                         @x2
                         Pulse.Lib.Task.Claimed@tok)
                        (Pulse.Lib.Task.state_res @x0 @x1 @x2 @x3))))
                     :qid @query.10))))
                 :qid @query.9)))))))))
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

; QUERY ID: (Pulse.Lib.Task.is_send_state_res, 1)
; STATUS: unsat
