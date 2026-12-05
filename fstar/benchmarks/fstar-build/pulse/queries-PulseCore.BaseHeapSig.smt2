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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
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
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.mem))
  :named function_token_typing_PulseCore.BaseHeapSig.mem))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid function_token_typing_PulseCore.Heap2.heap))
  :named function_token_typing_PulseCore.Heap2.heap))
; Lemma: PulseCore.Heap2.disjoint_sym
;;; Fact-ids: Name PulseCore.Heap2.disjoint_sym; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.Heap2.fsti(79,10-79,46)
     (iff
      ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fsti(79,11-79,25)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fsti(79,11-79,25)
       (PulseCore.Heap2.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fsti(79,31-79,45)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fsti(79,31-79,45)
       (PulseCore.Heap2.disjoint @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap2.disjoint_sym))
  :named lemma_PulseCore.Heap2.disjoint_sym))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.mem @u0))
      (HasType @x2 (PulseCore.BaseHeapSig.mem @u0)))
     (HasType (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.disjoint_mem))
  :named typing_PulseCore.BaseHeapSig.disjoint_mem))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid typing_PulseCore.BaseHeapSig.mem))
  :named typing_PulseCore.BaseHeapSig.mem))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(75,4-75,12); use=PulseCore.Heap2.fsti(75,4-75,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.disjoint @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.disjoint))
  :named typing_PulseCore.Heap2.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid typing_PulseCore.Heap2.heap))
  :named typing_PulseCore.Heap2.heap))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___60 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 35))))
    :pattern
     ((HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 35)))))
    :qid refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; haseq for Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 35)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 35)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 35)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1))))
    :qid haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; Encoding query formula : forall (m0: PulseCore.BaseHeapSig.mem)
;   (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;   (* - Could not prove post-condition *)
;   PulseCore.BaseHeapSig.disjoint_mem m0 m1 ==> PulseCore.Heap2.disjoint m0 m1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_mem’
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
      (and
       (HasType @x0 (PulseCore.BaseHeapSig.mem uu___60))
       (HasType @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___60 @x0))
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,73-15,75)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,73-15,75)
        (PulseCore.BaseHeapSig.disjoint_mem uu___60 @x0 @x1)))
      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fsti(15,73-15,75)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fsti(15,73-15,75)
       (Valid
        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fsti(15,73-15,75)
        (PulseCore.Heap2.disjoint uu___60 @x0 @x1))))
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

; QUERY ID: (PulseCore.BaseHeapSig.join_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
(declare-fun label_1 () Bool)
; _: mem -> prop
(declare-fun Tm_arrow_d7596da2852b346f595f5c8f942306cb (Universe) Term)
; kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u2)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
; interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
; Encoding query formula : forall (p: (_: PulseCore.BaseHeapSig.mem -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (m0: PulseCore.BaseHeapSig.mem).
;     (* - Could not prove post-condition *)
;     forall (m1: PulseCore.BaseHeapSig.mem).
;       p m0 /\ PulseCore.BaseHeapSig.disjoint_mem m0 m1 ==> PulseCore.BaseHeapSig.disjoint_mem m0 m1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_affine_mem_prop’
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
      (HasType @x0 (Tm_arrow_d7596da2852b346f595f5c8f942306cb uu___45))
      ;; def=PulseCore.BaseHeapSig.fsti(38,2-38,71); use=PulseCore.BaseHeapSig.fsti(38,2-38,71)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (PulseCore.BaseHeapSig.mem uu___45))
         ;; def=PulseCore.BaseHeapSig.fsti(38,9-38,71); use=PulseCore.BaseHeapSig.fsti(38,9-38,71)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (PulseCore.BaseHeapSig.mem uu___45))
             ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
              (ApplyTT @x0 @x1))
             ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
              (PulseCore.BaseHeapSig.disjoint_mem uu___45 @x1 @x2)))
            ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(38,68-38,70)
            (or
             label_1
             ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(38,68-38,70)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(38,68-38,70)
              (PulseCore.BaseHeapSig.disjoint_mem uu___45 @x1 @x2))))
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

; QUERY ID: (PulseCore.BaseHeapSig.is_affine_mem_prop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.BaseHeapSig.is_affine_mem_prop (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.hheap (Universe Term) Term)
(declare-fun PulseCore.Heap2.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.interp@tok (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun Tm_abs_424a81319c7add5a56d8108662cd6db7 (Universe Term Term) Term)
(declare-fun Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 (Universe Term) Term)
; p: slprop -> m: heap -> Prims.prop
(declare-fun Tm_arrow_43b27d1261a2c54468015690eac449c6 (Universe) Term)
; _: mem -> prop
(declare-fun Tm_arrow_d7596da2852b346f595f5c8f942306cb (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_6df5131b46d2247dad1442dbc618b817 (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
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
; interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
; interpretation_Tm_arrow_43b27d1261a2c54468015690eac449c6
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(151,14-151,45); use=PulseCore.Heap2.fsti(151,14-151,45)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_43b27d1261a2c54468015690eac449c6 @u1))
     (and
      ;; def=PulseCore.Heap2.fsti(151,14-151,45); use=PulseCore.Heap2.fsti(151,14-151,45)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (PulseCore.Heap2.slprop @u1)) (HasType @x3 (PulseCore.Heap2.heap @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_43b27d1261a2c54468015690eac449c6.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap2.fsti(151,14-151,45); use=PulseCore.Heap2.fsti(151,14-151,45)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap2.slprop @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_43b27d1261a2c54468015690eac449c6.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_43b27d1261a2c54468015690eac449c6 @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_43b27d1261a2c54468015690eac449c6))
  :named PulseCore.Heap2_interpretation_Tm_arrow_43b27d1261a2c54468015690eac449c6))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for PulseCore.BaseHeapSig.is_affine_mem_prop
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,4-36,22); use=PulseCore.BaseHeapSig.fsti(36,4-36,22)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.BaseHeapSig.mem @u0)
      (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u0 @x1)))
    :pattern ((PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1))
    :qid defn_equation_PulseCore.BaseHeapSig.is_affine_mem_prop))
  :named defn_equation_PulseCore.BaseHeapSig.is_affine_mem_prop))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for PulseCore.BaseHeapSig.is_affine_mem_prop
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,4-36,22); use=PulseCore.BaseHeapSig.fsti(36,4-36,22)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1))
     ;; def=PulseCore.BaseHeapSig.fsti(38,2-38,71); use=PulseCore.BaseHeapSig.fsti(38,2-38,71)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u0))
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u0))
         ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
          (PulseCore.BaseHeapSig.disjoint_mem @u0 @x2 @x3)))
        ;; def=PulseCore.BaseHeapSig.fsti(38,53-38,71); use=PulseCore.BaseHeapSig.fsti(38,53-38,71)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fsti(38,53-38,71); use=PulseCore.BaseHeapSig.fsti(38,53-38,71)
         (ApplyTT @x1 (PulseCore.BaseHeapSig.join_mem @u0 @x2 @x3))))
       :qid equation_PulseCore.BaseHeapSig.is_affine_mem_prop.1)))
    :pattern ((PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.is_affine_mem_prop))
  :named equation_PulseCore.BaseHeapSig.is_affine_mem_prop))
; Equation for PulseCore.BaseHeapSig.join_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.Heap2.join @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.join_mem))
  :named equation_PulseCore.BaseHeapSig.join_mem))
; Equation for PulseCore.BaseHeapSig.slprop
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.slprop @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid equation_PulseCore.BaseHeapSig.slprop))
  :named equation_PulseCore.BaseHeapSig.slprop))
; Equation for PulseCore.Heap2.hheap
;;; Fact-ids: Name PulseCore.Heap2.hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(171,4-171,9); use=PulseCore.Heap2.fsti(171,4-171,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.hheap @u0 @x1) (Tm_refine_6df5131b46d2247dad1442dbc618b817 @u0 @x1))
    :pattern ((PulseCore.Heap2.hheap @u0 @x1))
    :qid equation_PulseCore.Heap2.hheap))
  :named equation_PulseCore.Heap2.hheap))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.slprop))
  :named function_token_typing_PulseCore.BaseHeapSig.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(151,4-151,10); use=PulseCore.Heap2.fsti(151,4-151,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.interp@tok @u0) (Tm_arrow_43b27d1261a2c54468015690eac449c6 @u0))
    :pattern ((PulseCore.Heap2.interp@tok @u0))
    :qid function_token_typing_PulseCore.Heap2.interp))
  :named function_token_typing_PulseCore.Heap2.interp))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid function_token_typing_PulseCore.Heap2.slprop))
  :named function_token_typing_PulseCore.Heap2.slprop))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; interpretation_Tm_abs_424a81319c7add5a56d8108662cd6db7
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(38,9-38,71); use=PulseCore.BaseHeapSig.fsti(38,9-38,71)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_424a81319c7add5a56d8108662cd6db7 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x2 @x3) (PulseCore.BaseHeapSig.disjoint_mem @u1 @x3 @x0))
      (ApplyTT @x2 (PulseCore.BaseHeapSig.join_mem @u1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_424a81319c7add5a56d8108662cd6db7 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_424a81319c7add5a56d8108662cd6db7))
  :named interpretation_Tm_abs_424a81319c7add5a56d8108662cd6db7))
; interpretation_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(38,9-38,71); use=PulseCore.BaseHeapSig.fsti(38,9-38,71)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u1 @x2) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.BaseHeapSig.mem @u1)
      (Tm_abs_424a81319c7add5a56d8108662cd6db7 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33))
  :named interpretation_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33))
; kinding_Tm_arrow_43b27d1261a2c54468015690eac449c6
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(151,14-151,45); use=PulseCore.Heap2.fsti(151,14-151,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_43b27d1261a2c54468015690eac449c6 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_43b27d1261a2c54468015690eac449c6 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_43b27d1261a2c54468015690eac449c6))
  :named kinding_Tm_arrow_43b27d1261a2c54468015690eac449c6))
; kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(38,2-38,71); use=PulseCore.BaseHeapSig.fsti(38,2-38,71)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.BaseHeapSig.mem @u0)
       (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u0 @x1)))
     ;; def=PulseCore.BaseHeapSig.fsti(38,2-38,71); use=PulseCore.BaseHeapSig.fsti(38,2-38,71)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u0))
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u0))
         ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fsti(38,22-38,26); use=PulseCore.BaseHeapSig.fsti(38,22-38,26)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fsti(38,30-38,48); use=PulseCore.BaseHeapSig.fsti(38,30-38,48)
          (PulseCore.BaseHeapSig.disjoint_mem @u0 @x2 @x3)))
        ;; def=PulseCore.BaseHeapSig.fsti(38,53-38,71); use=PulseCore.BaseHeapSig.fsti(38,53-38,71)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fsti(38,53-38,71); use=PulseCore.BaseHeapSig.fsti(38,53-38,71)
         (ApplyTT @x1 (PulseCore.BaseHeapSig.join_mem @u0 @x2 @x3))))
       :qid l_quant_interp_7bab07451f36dc6364e8ca91b74fe864.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.BaseHeapSig.mem @u0)
        (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u0 @x1))))
    :qid l_quant_interp_7bab07451f36dc6364e8ca91b74fe864))
  :named l_quant_interp_7bab07451f36dc6364e8ca91b74fe864))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fsti(15,32-15,50)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_interpretation_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.hprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(166,11-166,34); use=PulseCore.Heap2.fsti(166,11-166,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6df5131b46d2247dad1442dbc618b817 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(166,20-166,32); use=PulseCore.Heap2.fsti(166,20-166,32)
      (Valid
       ;; def=PulseCore.Heap2.fsti(166,20-166,32); use=PulseCore.Heap2.fsti(166,20-166,32)
       (PulseCore.Heap2.interp @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6df5131b46d2247dad1442dbc618b817 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6df5131b46d2247dad1442dbc618b817))
  :named refinement_interpretation_Tm_refine_6df5131b46d2247dad1442dbc618b817))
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
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fsti(83,23-83,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(83,36-83,50)
      (Valid
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(83,36-83,50)
       (PulseCore.Heap2.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(151,4-151,10); use=PulseCore.Heap2.fsti(151,4-151,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Heap2.fsti(151,4-151,10); use=PulseCore.Heap2.fsti(151,4-151,10)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1) @x2)
       (PulseCore.Heap2.interp @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Heap2.interp.1))
    :pattern ((PulseCore.Heap2.interp@tok @u0))
    :qid token_correspondence_PulseCore.Heap2.interp))
  :named token_correspondence_PulseCore.Heap2.interp))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,4-36,22); use=PulseCore.BaseHeapSig.fsti(36,4-36,22)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
     (HasType (PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.is_affine_mem_prop @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.is_affine_mem_prop))
  :named typing_PulseCore.BaseHeapSig.is_affine_mem_prop))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.mem @u0))
      (HasType @x2 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)))
     (HasType (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.BaseHeapSig.mem @u0)))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.join_mem))
  :named typing_PulseCore.BaseHeapSig.join_mem))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid typing_PulseCore.BaseHeapSig.slprop))
  :named typing_PulseCore.BaseHeapSig.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(171,4-171,9); use=PulseCore.Heap2.fsti(171,4-171,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.slprop @u0))
     (HasType (PulseCore.Heap2.hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap2.hheap @u0 @x1))
    :qid typing_PulseCore.Heap2.hheap))
  :named typing_PulseCore.Heap2.hheap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(151,4-151,10); use=PulseCore.Heap2.fsti(151,4-151,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.interp @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.interp))
  :named typing_PulseCore.Heap2.interp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,4-83,8); use=PulseCore.Heap2.fsti(83,4-83,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1)))
     (HasType (PulseCore.Heap2.join @u0 @x1 @x2) (PulseCore.Heap2.heap @u0)))
    :pattern ((PulseCore.Heap2.join @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.join))
  :named typing_PulseCore.Heap2.join))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
; typing_Tm_abs_424a81319c7add5a56d8108662cd6db7
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(38,9-38,71); use=PulseCore.BaseHeapSig.fsti(38,9-38,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_424a81319c7add5a56d8108662cd6db7 @u0 @x1 @x2)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_424a81319c7add5a56d8108662cd6db7 @u0 @x1 @x2))
    :qid typing_Tm_abs_424a81319c7add5a56d8108662cd6db7))
  :named typing_Tm_abs_424a81319c7add5a56d8108662cd6db7))
; typing_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(38,9-38,71); use=PulseCore.BaseHeapSig.fsti(38,9-38,71)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u0 @x1)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 @u0 @x1))
    :qid typing_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33))
  :named typing_Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33))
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
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.interp @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
    :qid @kick_partial_app_e3322eb2d368c51b6ee2c9880f7a683d))
  :named @kick_partial_app_e3322eb2d368c51b6ee2c9880f7a683d))

; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (forall (h0: PulseCore.Heap2.hheap p)
;         (h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint h0 h1}).
;         PulseCore.Heap2.interp p h0 <==> PulseCore.Heap2.interp p (PulseCore.Heap2.join h0 h1)) ==>
;     PulseCore.BaseHeapSig.is_affine_mem_prop (PulseCore.Heap2.interp p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let interp’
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
      (HasType @x0 (PulseCore.BaseHeapSig.slprop a))
      ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=PulseCore.Heap2.fsti(227,6-228,49); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
          (forall ((@x2 Term) (@x3 Term))
           (! (implies
             (and
              (HasType @x2 (PulseCore.Heap2.hheap a @x0))
              (HasType @x3 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c a @x2)))
             ;; def=PulseCore.Heap2.fsti(228,8-228,48); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
             (iff
              ;; def=PulseCore.Heap2.fsti(228,8-228,20); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
              (Valid
               ;; def=PulseCore.Heap2.fsti(228,8-228,20); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
               (PulseCore.Heap2.interp a @x0 @x2))
              ;; def=PulseCore.Heap2.fsti(228,26-228,48); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
              (Valid
               ;; def=PulseCore.Heap2.fsti(228,26-228,48); use=PulseCore.BaseHeapSig.fst(6,5-6,27)
               (PulseCore.Heap2.interp a @x0 (PulseCore.Heap2.join a @x2 @x3)))))
            :qid @query.2)))
         ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(7,2-7,13)
         (or
          label_1
          ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(7,2-7,13)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(7,2-7,13)
           (PulseCore.BaseHeapSig.is_affine_mem_prop a (ApplyTT (PulseCore.Heap2.interp@tok a) @x0)))))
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

; QUERY ID: (PulseCore.BaseHeapSig.interp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.affine_mem_prop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.interp (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.interp@tok (Universe) Term)
(declare-fun PulseCore.Heap2.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap2.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap2.heap_prop_is_affine (Universe Term) Term)
(declare-fun Tm_abs_6f14471b97cce6e7146b26934f611058 (Universe Term Term) Term)
(declare-fun Tm_abs_78ec8a5cfd41137617f79c77673ea294 (Universe Term) Term)
; p: slprop -> affine_mem_prop
(declare-fun Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de (Universe) Term)
; _: heap -> Prims.prop
(declare-fun Tm_arrow_d226326c1fdfbeb041375effaed2be94 (Universe) Term)
(declare-fun Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 (Universe) Term)
(declare-fun Tm_refine_4152576afcfafee641d8a0ae330cb9d2 (Universe Term) Term)
(declare-fun Tm_refine_7645a3b75e20e678bb5c65cd40767eac (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.interp @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
    :qid @kick_partial_app_d37a4642e964370ec9f0ad36807092fe))
  :named @kick_partial_app_d37a4642e964370ec9f0ad36807092fe))
; interpretation_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,14-43,47); use=PulseCore.BaseHeapSig.fsti(43,14-43,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(43,14-43,47); use=PulseCore.BaseHeapSig.fsti(43,14-43,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.slprop @u1))
         (HasType (ApplyTT @x0 @x2) (PulseCore.BaseHeapSig.affine_mem_prop @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
; interpretation_Tm_arrow_d226326c1fdfbeb041375effaed2be94
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u1))
     (and
      ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap2.heap @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_d226326c1fdfbeb041375effaed2be94.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
  :named PulseCore.Heap2_interpretation_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
; Equation for PulseCore.Heap2.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,4-131,23); use=PulseCore.Heap2.fsti(131,4-131,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap2.heap_prop_is_affine @u0 @x1)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.Heap2.heap @u0)
      (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u0 @x1)))
    :pattern ((PulseCore.Heap2.heap_prop_is_affine @u0 @x1))
    :qid defn_equation_PulseCore.Heap2.heap_prop_is_affine))
  :named defn_equation_PulseCore.Heap2.heap_prop_is_affine))
; Equation for PulseCore.BaseHeapSig.affine_mem_prop
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(40,4-40,19); use=PulseCore.BaseHeapSig.fsti(40,4-40,19)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.BaseHeapSig.affine_mem_prop @u0)
     (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0))
    :pattern ((PulseCore.BaseHeapSig.affine_mem_prop @u0))
    :qid equation_PulseCore.BaseHeapSig.affine_mem_prop))
  :named equation_PulseCore.BaseHeapSig.affine_mem_prop))
; Equation for PulseCore.BaseHeapSig.interp
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.interp))
  :named equation_PulseCore.BaseHeapSig.interp))
; Equation for PulseCore.Heap2.a_heap_prop
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap2.a_heap_prop @u0) (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid equation_PulseCore.Heap2.a_heap_prop))
  :named equation_PulseCore.Heap2.a_heap_prop))
; Equation for PulseCore.Heap2.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,4-131,23); use=PulseCore.Heap2.fsti(131,4-131,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.Heap2.heap_prop_is_affine @u0 @x1))
     ;; def=PulseCore.Heap2.fsti(132,2-132,69); use=PulseCore.Heap2.fsti(132,2-132,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap2.heap @u0))
         (HasType @x3 (PulseCore.Heap2.heap @u0))
         ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
         (Valid
          ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
         (Valid
          ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
          (PulseCore.Heap2.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap2.fsti(132,55-132,69); use=PulseCore.Heap2.fsti(132,55-132,69)
        (Valid
         ;; def=PulseCore.Heap2.fsti(132,55-132,69); use=PulseCore.Heap2.fsti(132,55-132,69)
         (ApplyTT @x1 (PulseCore.Heap2.join @u0 @x2 @x3))))
       :qid equation_PulseCore.Heap2.heap_prop_is_affine.1)))
    :pattern ((PulseCore.Heap2.heap_prop_is_affine @u0 @x1))
    :qid equation_PulseCore.Heap2.heap_prop_is_affine))
  :named equation_PulseCore.Heap2.heap_prop_is_affine))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(40,4-40,19); use=PulseCore.BaseHeapSig.fsti(40,4-40,19)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.affine_mem_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.affine_mem_prop @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.affine_mem_prop))
  :named function_token_typing_PulseCore.BaseHeapSig.affine_mem_prop))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.BaseHeapSig.interp@tok @u0)
     (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0))
    :pattern ((PulseCore.BaseHeapSig.interp@tok @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.interp))
  :named function_token_typing_PulseCore.BaseHeapSig.interp))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid function_token_typing_PulseCore.Heap2.a_heap_prop))
  :named function_token_typing_PulseCore.Heap2.a_heap_prop))
; haseq for Tm_refine_08e393b54235e81c11e2c51ca6ea3f12
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,2-41,45); use=PulseCore.BaseHeapSig.fsti(41,2-41,45)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0))))
    :qid haseqTm_refine_08e393b54235e81c11e2c51ca6ea3f12))
  :named haseqTm_refine_08e393b54235e81c11e2c51ca6ea3f12))
; haseq for Tm_refine_7645a3b75e20e678bb5c65cd40767eac
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0))))
    :qid haseqTm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named haseqTm_refine_7645a3b75e20e678bb5c65cd40767eac))
; interpretation_Tm_abs_6f14471b97cce6e7146b26934f611058
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(132,9-132,69); use=PulseCore.Heap2.fsti(132,9-132,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6f14471b97cce6e7146b26934f611058 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x2 @x3) (PulseCore.Heap2.disjoint @u1 @x3 @x0))
      (ApplyTT @x2 (PulseCore.Heap2.join @u1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_6f14471b97cce6e7146b26934f611058 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6f14471b97cce6e7146b26934f611058))
  :named interpretation_Tm_abs_6f14471b97cce6e7146b26934f611058))
; interpretation_Tm_abs_78ec8a5cfd41137617f79c77673ea294
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(132,9-132,69); use=PulseCore.Heap2.fsti(132,9-132,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u1 @x2) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap2.heap @u1)
      (Tm_abs_6f14471b97cce6e7146b26934f611058 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_78ec8a5cfd41137617f79c77673ea294))
  :named interpretation_Tm_abs_78ec8a5cfd41137617f79c77673ea294))
; kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,14-43,47); use=PulseCore.BaseHeapSig.fsti(43,14-43,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
  :named kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
; kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
  :named kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(132,2-132,69); use=PulseCore.Heap2.fsti(132,2-132,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap2.heap @u0)
       (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u0 @x1)))
     ;; def=PulseCore.Heap2.fsti(132,2-132,69); use=PulseCore.Heap2.fsti(132,2-132,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap2.heap @u0))
         (HasType @x3 (PulseCore.Heap2.heap @u0))
         ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
         (Valid
          ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
         (Valid
          ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
          (PulseCore.Heap2.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap2.fsti(132,55-132,69); use=PulseCore.Heap2.fsti(132,55-132,69)
        (Valid
         ;; def=PulseCore.Heap2.fsti(132,55-132,69); use=PulseCore.Heap2.fsti(132,55-132,69)
         (ApplyTT @x1 (PulseCore.Heap2.join @u0 @x2 @x3))))
       :qid l_quant_interp_4bbd653b830309f6d2f4a067473c6f40.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u0 @x1))))
    :qid l_quant_interp_4bbd653b830309f6d2f4a067473c6f40))
  :named l_quant_interp_4bbd653b830309f6d2f4a067473c6f40))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,2-41,45); use=PulseCore.BaseHeapSig.fsti(41,2-41,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fsti(41,23-41,43)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fsti(41,23-41,43)
       (PulseCore.BaseHeapSig.is_affine_mem_prop @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u2)))
    :qid refinement_interpretation_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
  :named refinement_interpretation_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.as_slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(156,32-156,70); use=PulseCore.Heap2.fsti(156,32-156,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4152576afcfafee641d8a0ae330cb9d2 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.slprop @u2))
      ;; def=PulseCore.Heap2.fsti(156,41-156,69); use=PulseCore.Heap2.fsti(156,41-156,69)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap2.heap @u2))
         ;; def=PulseCore.Heap2.fsti(156,50-156,69); use=PulseCore.Heap2.fsti(156,50-156,69)
         (iff
          ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fsti(156,50-156,60)
          (Valid
           ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fsti(156,50-156,60)
           (PulseCore.Heap2.interp @u2 @x1 @x4))
          ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fsti(156,66-156,69)
          (Valid
           ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fsti(156,66-156,69)
           (ApplyTT @x3 @x4))))
        :qid refinement_interpretation_Tm_refine_4152576afcfafee641d8a0ae330cb9d2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4152576afcfafee641d8a0ae330cb9d2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4152576afcfafee641d8a0ae330cb9d2))
  :named refinement_interpretation_Tm_refine_4152576afcfafee641d8a0ae330cb9d2))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u2))
      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fsti(137,37-137,58)
      (Valid
       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fsti(137,37-137,58)
       (PulseCore.Heap2.heap_prop_is_affine @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u2)))
    :qid refinement_interpretation_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_interpretation_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
; refinement kinding
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,2-41,45); use=PulseCore.BaseHeapSig.fsti(41,2-41,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
  :named refinement_kinding_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1)
       (PulseCore.BaseHeapSig.interp @u0 @x1))
      :pattern ((ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
      :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
      :qid token_correspondence_PulseCore.BaseHeapSig.interp.1))
    :pattern ((PulseCore.BaseHeapSig.interp@tok @u0))
    :qid token_correspondence_PulseCore.BaseHeapSig.interp))
  :named token_correspondence_PulseCore.BaseHeapSig.interp))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(40,4-40,19); use=PulseCore.BaseHeapSig.fsti(40,4-40,19)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.affine_mem_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.affine_mem_prop @u0))
    :qid typing_PulseCore.BaseHeapSig.affine_mem_prop))
  :named typing_PulseCore.BaseHeapSig.affine_mem_prop))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.BaseHeapSig.slprop @u0))
     (HasType (PulseCore.BaseHeapSig.interp @u0 @x1) (PulseCore.BaseHeapSig.affine_mem_prop @u0)))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.interp))
  :named typing_PulseCore.BaseHeapSig.interp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid typing_PulseCore.Heap2.a_heap_prop))
  :named typing_PulseCore.Heap2.a_heap_prop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.as_slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(156,4-156,13); use=PulseCore.Heap2.fsti(156,4-156,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.a_heap_prop @u0))
     (HasType
      (PulseCore.Heap2.as_slprop @u0 @x1)
      (Tm_refine_4152576afcfafee641d8a0ae330cb9d2 @u0 @x1)))
    :pattern ((PulseCore.Heap2.as_slprop @u0 @x1))
    :qid typing_PulseCore.Heap2.as_slprop))
  :named typing_PulseCore.Heap2.as_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,4-131,23); use=PulseCore.Heap2.fsti(131,4-131,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
     (HasType (PulseCore.Heap2.heap_prop_is_affine @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap2.heap_prop_is_affine @u0 @x1))
    :qid typing_PulseCore.Heap2.heap_prop_is_affine))
  :named typing_PulseCore.Heap2.heap_prop_is_affine))
; typing_Tm_abs_6f14471b97cce6e7146b26934f611058
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(132,9-132,69); use=PulseCore.Heap2.fsti(132,9-132,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6f14471b97cce6e7146b26934f611058 @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_6f14471b97cce6e7146b26934f611058 @u0 @x1 @x2))
    :qid typing_Tm_abs_6f14471b97cce6e7146b26934f611058))
  :named typing_Tm_abs_6f14471b97cce6e7146b26934f611058))
; typing_Tm_abs_78ec8a5cfd41137617f79c77673ea294
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(132,9-132,69); use=PulseCore.Heap2.fsti(132,9-132,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u0 @x1)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_78ec8a5cfd41137617f79c77673ea294 @u0 @x1))
    :qid typing_Tm_abs_78ec8a5cfd41137617f79c77673ea294))
  :named typing_Tm_abs_78ec8a5cfd41137617f79c77673ea294))
(push) ;; push{1
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_6ddb9a6436ec0d0f1700977294f678eb (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,41-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ddb9a6436ec0d0f1700977294f678eb))
  :named refinement_kinding_Tm_refine_6ddb9a6436ec0d0f1700977294f678eb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,41-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
       (ApplyTT @x3 @x4))
      ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
       (PulseCore.Heap2.disjoint @u2 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6ddb9a6436ec0d0f1700977294f678eb))
  :named refinement_interpretation_Tm_refine_6ddb9a6436ec0d0f1700977294f678eb))
; haseq for Tm_refine_6ddb9a6436ec0d0f1700977294f678eb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,41-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6ddb9a6436ec0d0f1700977294f678eb))
  :named haseqTm_refine_6ddb9a6436ec0d0f1700977294f678eb))

; _: squash (p h0 /\ H2.disjoint h0 h1) -> prop
(declare-fun Tm_arrow_4b2829c8d036dcbf22041830bb45c16a (Universe Term Term Term) Term)
; kinding_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))
  :named kinding_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))
; interpretation_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb @u1 @x2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u1 @x2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_4b2829c8d036dcbf22041830bb45c16a))




(declare-fun Tm_abs_83e83e8d8cfe24bea9d116174251acc5 (Universe Term Term Term) Term)
; typing_Tm_abs_83e83e8d8cfe24bea9d116174251acc5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_83e83e8d8cfe24bea9d116174251acc5 @u0 @x1 @x2 @x3)
     (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_83e83e8d8cfe24bea9d116174251acc5 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_83e83e8d8cfe24bea9d116174251acc5))
  :named typing_Tm_abs_83e83e8d8cfe24bea9d116174251acc5))
; interpretation_Tm_abs_83e83e8d8cfe24bea9d116174251acc5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_83e83e8d8cfe24bea9d116174251acc5 @u1 @x2 @x3 @x4) @x0)
     (ApplyTT @x2 (PulseCore.Heap2.join @u1 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_83e83e8d8cfe24bea9d116174251acc5 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_83e83e8d8cfe24bea9d116174251acc5))
  :named interpretation_Tm_abs_83e83e8d8cfe24bea9d116174251acc5))


(declare-fun Tm_refine_fbbfed018b2893c511a25154591a17f5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fbbfed018b2893c511a25154591a17f5))
  :named refinement_kinding_Tm_refine_fbbfed018b2893c511a25154591a17f5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (PulseCore.Heap2.heap @u2))
          ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
           (ApplyTT @x3 @x4))
          ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
           (PulseCore.Heap2.disjoint @u2 @x4 @x5)))
         ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
          (ApplyTT @x3 (PulseCore.Heap2.join @u2 @x4 @x5))))
        :qid refinement_interpretation_Tm_refine_fbbfed018b2893c511a25154591a17f5.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fbbfed018b2893c511a25154591a17f5))
  :named refinement_interpretation_Tm_refine_fbbfed018b2893c511a25154591a17f5))
; haseq for Tm_refine_fbbfed018b2893c511a25154591a17f5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u0 @x1 @x2))))
    :qid haseqTm_refine_fbbfed018b2893c511a25154591a17f5))
  :named haseqTm_refine_fbbfed018b2893c511a25154591a17f5))
; x: H2.heap -> squash (forall (h1: H2.heap). p x /\ H2.disjoint x h1 ==> p (H2.join x h1))
(declare-fun Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 (Universe Term) Term)
; kinding_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,27-9,38); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
  :named kinding_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,27-9,38); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u2 @x3)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
; interpretation_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,27-9,38); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u1 @x2))
     (and
      ;; def=PulseCore.BaseHeapSig.fst(9,27-9,38); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Heap2.heap @u1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_fbbfed018b2893c511a25154591a17f5 @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 @u1 @x2)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_fd751df9ad9d3652bb2d4321d396da87))
(declare-fun Tm_refine_931748ae8d300658e19915056b3e9743 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_931748ae8d300658e19915056b3e9743 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_931748ae8d300658e19915056b3e9743 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_931748ae8d300658e19915056b3e9743))
  :named refinement_kinding_Tm_refine_931748ae8d300658e19915056b3e9743))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_931748ae8d300658e19915056b3e9743 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap2.heap @u2))
         ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (PulseCore.Heap2.heap @u2))
             ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
              (ApplyTT @x3 @x4))
             ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
              (PulseCore.Heap2.disjoint @u2 @x4 @x5)))
            ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
            (Valid
             ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
             (ApplyTT @x3 (PulseCore.Heap2.join @u2 @x4 @x5))))
           :qid refinement_interpretation_Tm_refine_931748ae8d300658e19915056b3e9743.2)))
        :qid refinement_interpretation_Tm_refine_931748ae8d300658e19915056b3e9743.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_931748ae8d300658e19915056b3e9743 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_931748ae8d300658e19915056b3e9743))
  :named refinement_interpretation_Tm_refine_931748ae8d300658e19915056b3e9743))
; haseq for Tm_refine_931748ae8d300658e19915056b3e9743
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_931748ae8d300658e19915056b3e9743 @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_931748ae8d300658e19915056b3e9743 @u0 @x1))))
    :qid haseqTm_refine_931748ae8d300658e19915056b3e9743))
  :named haseqTm_refine_931748ae8d300658e19915056b3e9743))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_d3ae76ff1ce8854abcef36065180145c))
  :named @kick_partial_app_d3ae76ff1ce8854abcef36065180145c))


; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap2.heap @u0)
       (Tm_abs_6f14471b97cce6e7146b26934f611058 @u0 @x1 @x2)))
     ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 (PulseCore.Heap2.heap @u0))
         ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
          (PulseCore.Heap2.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,71-9,88)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(9,71-9,88)
         (ApplyTT @x1 (PulseCore.Heap2.join @u0 @x2 @x3))))
       :qid l_quant_interp_a283f254686ebfbc3b353bdd8d81baf8.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_6f14471b97cce6e7146b26934f611058 @u0 @x1 @x2))))
    :qid l_quant_interp_a283f254686ebfbc3b353bdd8d81baf8))
  :named l_quant_interp_a283f254686ebfbc3b353bdd8d81baf8))


; Encoding query formula : forall (p: PulseCore.BaseHeapSig.affine_mem_prop).
;   (* - Could not prove post-condition *)
;   (forall (h0: PulseCore.Heap2.heap).
;       (* - Could not prove post-condition *)
;       forall (h1: PulseCore.Heap2.heap).
;         (* - Could not prove post-condition *)
;         p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> PulseCore.Heap2.disjoint h0 h1) /\
;   (forall (any_result: (_: PulseCore.Heap2.heap -> Prims.prop)).
;       (fun h0 ->
;           forall (h1: PulseCore.Heap2.heap).
;             p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> p (PulseCore.Heap2.join h0 h1)) ==
;       any_result ==>
;       (forall (h0: PulseCore.Heap2.heap).
;           (* - Could not prove post-condition *)
;           (forall (h1: PulseCore.Heap2.heap).
;               (* - Could not prove post-condition *)
;               p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> PulseCore.Heap2.disjoint h0 h1) /\
;           (forall (any_result: (_: PulseCore.Heap2.heap -> Prims.prop)).
;               (fun h1 -> p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> p (PulseCore.Heap2.join h0 h1)) ==
;               any_result ==>
;               (forall (h1: PulseCore.Heap2.heap).
;                   (* - Could not prove post-condition *)
;                   (p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> PulseCore.Heap2.disjoint h0 h1) /\
;                   (forall (_: Prims.squash (p h0 /\ PulseCore.Heap2.disjoint h0 h1)).
;                       (* - Could not prove post-condition *) PulseCore.Heap2.disjoint h0 h1) /\
;                   (forall (any_result:
;                       (_: Prims.squash (p h0 /\ PulseCore.Heap2.disjoint h0 h1) -> Prims.prop)).
;                       (fun _ -> p (PulseCore.Heap2.join h0 h1)) == any_result ==>
;                       (forall (_: Prims.squash (p h0 /\ PulseCore.Heap2.disjoint h0 h1)).
;                           (* - Could not prove post-condition *)
;                           PulseCore.BaseHeapSig.disjoint_mem h0 h1 /\
;                           (forall (pure_result: Prims.unit).
;                               PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                               p (PulseCore.Heap2.join h0 h1))))))) /\
;       (forall (any_result:
;           (x: PulseCore.Heap2.heap
;               -> Prims.squash (forall (h1: PulseCore.Heap2.heap).
;                       p x /\ PulseCore.Heap2.disjoint x h1 ==> p (PulseCore.Heap2.join x h1))))
;           (any_result:
;           Prims.squash (forall (x: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap).
;                 p x /\ PulseCore.Heap2.disjoint x h1 ==> p (PulseCore.Heap2.join x h1)))
;           (any_result:
;           Prims.squash (forall (x: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap).
;                 p x /\ PulseCore.Heap2.disjoint x h1 ==> p (PulseCore.Heap2.join x h1))).
;           (PulseCore.BaseHeapSig.is_affine_mem_prop p ==> PulseCore.Heap2.heap_prop_is_affine p) /\
;           (forall (any_result: PulseCore.BaseHeapSig.affine_mem_prop).
;               p == any_result ==>
;               (forall (any_result:
;                   p:
;                   PulseCore.Heap2.slprop
;                     {forall (h: PulseCore.Heap2.heap). PulseCore.Heap2.interp p h <==> p h}).
;                   PulseCore.Heap2.as_slprop p == any_result ==>
;                   (forall (h: PulseCore.Heap2.heap).
;                       PulseCore.Heap2.interp (PulseCore.Heap2.as_slprop p) h <==> p h) ==>
;                   (forall (h: PulseCore.BaseHeapSig.mem).
;                       PulseCore.BaseHeapSig.interp (PulseCore.Heap2.as_slprop p) h <==> p h)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_slprop’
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
      (HasType @x0 (PulseCore.BaseHeapSig.affine_mem_prop uu___26))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
      (and
       ;; def=PulseCore.BaseHeapSig.fst(9,2-11,16); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (PulseCore.Heap2.heap uu___26))
          ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (PulseCore.Heap2.heap uu___26))
              ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
               (ApplyTT @x0 @x1))
              ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
               (PulseCore.Heap2.disjoint uu___26 @x1 @x2)))
             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
             (or
              label_1
              ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
              (Valid
               ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
               (PulseCore.Heap2.disjoint uu___26 @x1 @x2))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 uu___26))
           ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
           (= (Tm_abs_78ec8a5cfd41137617f79c77673ea294 uu___26 @x0) @x1))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
          (and
           ;; def=PulseCore.BaseHeapSig.fst(9,2-11,16); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (PulseCore.Heap2.heap uu___26))
              ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
              (and
               ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (PulseCore.Heap2.heap uu___26))
                   ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(9,41-9,45)
                    (ApplyTT @x0 @x2))
                   ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(9,49-9,66)
                    (PulseCore.Heap2.disjoint uu___26 @x2 @x3)))
                  ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
                  (or
                   label_2
                   ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
                    (PulseCore.Heap2.disjoint uu___26 @x2 @x3))))
                 :qid @query.5))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 uu___26))
                   ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
                   (= (Tm_abs_6f14471b97cce6e7146b26934f611058 uu___26 @x0 @x2) @x3))
                  ;; def=PulseCore.BaseHeapSig.fst(9,2-10,55); use=PulseCore.BaseHeapSig.fst(9,2-10,55)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (PulseCore.Heap2.heap uu___26))
                     ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                     (and
                      (implies
                       ;; def=PulseCore.BaseHeapSig.fst(9,41-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                       (and
                        ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(9,41-9,45); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                         (ApplyTT @x0 @x2))
                        ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(9,49-9,66); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                         (PulseCore.Heap2.disjoint uu___26 @x2 @x4)))
                       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
                       (or
                        label_3
                        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                        (Valid
                         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                         (PulseCore.Heap2.disjoint uu___26 @x2 @x4))))
                      ;; def=PulseCore.BaseHeapSig.fst(10,4-10,55); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType
                          @x5
                          (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb uu___26 @x0 @x2 @x4))
                         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(9,85-9,87)
                         (or
                          label_4
                          ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                          (Valid
                           ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                           (PulseCore.Heap2.disjoint uu___26 @x2 @x4))))
                        :qid @query.8))
                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (Tm_arrow_4b2829c8d036dcbf22041830bb45c16a uu___26 @x0 @x2 @x4))
                          ;; def=FStar.Classical.Sugar.fsti(124,9-124,10); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                          (= (Tm_abs_83e83e8d8cfe24bea9d116174251acc5 uu___26 @x0 @x2 @x4) @x5))
                         ;; def=PulseCore.BaseHeapSig.fst(10,4-10,55); use=PulseCore.BaseHeapSig.fst(10,4-10,55)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType
                             @x6
                             (Tm_refine_6ddb9a6436ec0d0f1700977294f678eb uu___26 @x0 @x2 @x4))
                            ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                            (and
                             ;; def=PulseCore.BaseHeapSig.fst(10,37-10,55); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                             (or
                              label_5
                              ;; def=PulseCore.BaseHeapSig.fst(10,37-10,55); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                              (Valid
                               ;; def=PulseCore.BaseHeapSig.fst(10,37-10,55); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                               (PulseCore.BaseHeapSig.disjoint_mem uu___26 @x2 @x4)))
                             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Prims.unit)
                                 ;; def=PulseCore.BaseHeapSig.fst(10,37-10,55); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                                 (Valid
                                  ;; def=PulseCore.BaseHeapSig.fst(10,37-10,55); use=PulseCore.BaseHeapSig.fst(10,30-10,36)
                                  (PulseCore.BaseHeapSig.disjoint_mem uu___26 @x2 @x4)))
                                ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(10,30-10,55)
                                (or
                                 label_6
                                 ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(10,30-10,55)
                                 (Valid
                                  ;; def=PulseCore.BaseHeapSig.fst(9,71-9,88); use=PulseCore.BaseHeapSig.fst(10,30-10,55)
                                  (ApplyTT @x0 (PulseCore.Heap2.join uu___26 @x2 @x4)))))
                               :qid @query.11))))
                           :qid @query.10)))
                        :qid @query.9))))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.4))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_arrow_fd751df9ad9d3652bb2d4321d396da87 uu___26 @x0))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_refine_931748ae8d300658e19915056b3e9743 uu___26 @x0))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 (Tm_refine_931748ae8d300658e19915056b3e9743 uu___26 @x0))
                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                    (and
                     (implies
                      ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(11,15-11,16)
                      (Valid
                       ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(11,15-11,16)
                       (PulseCore.BaseHeapSig.is_affine_mem_prop uu___26 @x0))
                      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.BaseHeapSig.fst(11,15-11,16)
                      (or
                       label_7
                       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.BaseHeapSig.fst(11,15-11,16)
                       (Valid
                        ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.BaseHeapSig.fst(11,15-11,16)
                        (PulseCore.Heap2.heap_prop_is_affine uu___26 @x0))))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (PulseCore.BaseHeapSig.affine_mem_prop uu___26))
                         ;; def=PulseCore.Heap2.fsti(156,15-156,16); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                         (= @x0 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_refine_4152576afcfafee641d8a0ae330cb9d2 uu___26 @x0))
                            ;; def=PulseCore.BaseHeapSig.fst(8,36-11,16); use=PulseCore.BaseHeapSig.fst(9,2-11,16)
                            (= (PulseCore.Heap2.as_slprop uu___26 @x0) @x6)
                            ;; def=PulseCore.Heap2.fsti(156,41-156,69); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 (PulseCore.Heap2.heap uu___26))
                               ;; def=PulseCore.Heap2.fsti(156,50-156,69); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                               (iff
                                ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                (Valid
                                 ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                 (PulseCore.Heap2.interp
                                  uu___26
                                  (PulseCore.Heap2.as_slprop uu___26 @x0)
                                  @x7))
                                ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                (Valid
                                 ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                 (ApplyTT @x0 @x7))))
                              :qid @query.17)))
                           ;; def=PulseCore.BaseHeapSig.fst(8,45-8,74); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                           (forall ((@x7 Term))
                            (! (implies
                              (HasType @x7 (PulseCore.BaseHeapSig.mem uu___26))
                              ;; def=PulseCore.BaseHeapSig.fst(8,55-8,74); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                              (or
                               label_8
                               ;; def=PulseCore.BaseHeapSig.fst(8,55-8,74); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                               (iff
                                ;; def=PulseCore.BaseHeapSig.fst(8,55-8,65); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(8,55-8,65); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                 (ApplyTT
                                  (ApplyTT
                                   (PulseCore.BaseHeapSig.interp@tok uu___26)
                                   (PulseCore.Heap2.as_slprop uu___26 @x0))
                                  @x7))
                                ;; def=PulseCore.BaseHeapSig.fst(8,71-8,74); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(8,71-8,74); use=PulseCore.BaseHeapSig.fst(11,2-11,16)
                                 (ApplyTT @x0 @x7)))))
                             :qid @query.18)))
                          :qid @query.16)))
                       :qid @query.15))))
                   :qid @query.14)))
                :qid @query.13)))
             :qid @query.12))))
         :qid @query.3))))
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

; QUERY ID: (PulseCore.BaseHeapSig.as_slprop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___5 () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 (Universe Term) Term)
; typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,10-13,11); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u0 @x1)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u0 @x1))
    :qid typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
  :named typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
; interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,10-13,11); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u1 @x2) @x0) @x2)
    :pattern ((ApplyTT (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
  :named interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
; Encoding query formula : forall (p: Prims.prop).
;   (* - Could not prove post-condition *) PulseCore.BaseHeapSig.is_affine_mem_prop (fun _ -> p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure’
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
      (HasType @x0 Prims.prop)
      ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
      (or
       label_1
       ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fsti(41,23-41,43); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
        (PulseCore.BaseHeapSig.is_affine_mem_prop
         uu___5
         (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 uu___5 @x0)))))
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

; QUERY ID: (PulseCore.BaseHeapSig.pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun PulseCore.BaseHeapSig.star (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_db111823925798cc41b170fcbced0960))
  :named @kick_partial_app_db111823925798cc41b170fcbced0960))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for PulseCore.BaseHeapSig.star
;;; Fact-ids: Name PulseCore.BaseHeapSig.star; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(50,4-50,8); use=PulseCore.BaseHeapSig.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.star @u0 @x1 @x2) (PulseCore.Heap2.star @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.star @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.star))
  :named equation_PulseCore.BaseHeapSig.star))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.star; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(50,4-50,8); use=PulseCore.BaseHeapSig.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.BaseHeapSig.slprop @u0))
      (HasType @x2 (PulseCore.BaseHeapSig.slprop @u0)))
     (HasType (PulseCore.BaseHeapSig.star @u0 @x1 @x2) (PulseCore.BaseHeapSig.slprop @u0)))
    :pattern ((PulseCore.BaseHeapSig.star @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.star))
  :named typing_PulseCore.BaseHeapSig.star))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(194,4-194,8); use=PulseCore.Heap2.fsti(194,4-194,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.slprop @u0)))
     (HasType (PulseCore.Heap2.star @u0 @x1 @x2) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.star @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.star))
  :named typing_PulseCore.Heap2.star))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_7563a94d9b03fb293c1d5d5669834df9))
  :named @kick_partial_app_7563a94d9b03fb293c1d5d5669834df9))








(declare-fun Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
  :named refinement_kinding_Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
      (exists ((@x6 Term) (@x7 Term))
       (! (and
         (HasType @x6 (PulseCore.BaseHeapSig.mem @u2))
         (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x6))
         ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (PulseCore.BaseHeapSig.disjoint_mem @u2 @x6 @x7))
         ;; def=PulseCore.BaseHeapSig.fst(18,42-18,61); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (= @x3 (PulseCore.BaseHeapSig.join_mem @u2 @x6 @x7))
         ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x6))
         ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x7)))
        :qid refinement_interpretation_Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
  :named refinement_interpretation_Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
; haseq for Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
  :named haseqTm_refine_16e5864b6f0c6e3d8149c549cb7b1a06))
; _: squash (interp (star p q) m)   -> squash (exists (m0: mem) (m1: mem{disjoint_mem m0 m1}).           disjoint_mem m0 m1 /\ m == join_mem m0 m1 /\ interp p m0 /\ interp q m1)
(declare-fun Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 (Universe Term Term Term) Term)
; kinding_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))
  :named kinding_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))
; interpretation_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (Prims.squash
           (ApplyTT
            (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) (PulseCore.BaseHeapSig.star @u1 @x2 @x3))
            @x4)))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_16e5864b6f0c6e3d8149c549cb7b1a06 @u1 @x4 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 @u1 @x2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_f1b1b127adc140285a133bd7ef20cd66))




(declare-fun Tm_refine_e5343911fce7430d2fb21e6146f6c631 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e5343911fce7430d2fb21e6146f6c631))
  :named refinement_kinding_Tm_refine_e5343911fce7430d2fb21e6146f6c631))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
      (implies
       ;; def=PulseCore.BaseHeapSig.fst(17,12-17,33); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(17,12-17,33); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
        (ApplyTT
         (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x3 @x4))
         @x5))
       ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
       (exists ((@x6 Term) (@x7 Term))
        (! (and
          (HasType @x6 (PulseCore.BaseHeapSig.mem @u2))
          (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x6))
          ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x6 @x7))
          ;; def=PulseCore.BaseHeapSig.fst(18,42-18,61); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (= @x5 (PulseCore.BaseHeapSig.join_mem @u2 @x6 @x7))
          ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x3) @x6))
          ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x7)))
         :qid refinement_interpretation_Tm_refine_e5343911fce7430d2fb21e6146f6c631.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e5343911fce7430d2fb21e6146f6c631))
  :named refinement_interpretation_Tm_refine_e5343911fce7430d2fb21e6146f6c631))
; haseq for Tm_refine_e5343911fce7430d2fb21e6146f6c631
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e5343911fce7430d2fb21e6146f6c631 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e5343911fce7430d2fb21e6146f6c631))
  :named haseqTm_refine_e5343911fce7430d2fb21e6146f6c631))








(declare-fun Tm_refine_5a98a4444859dfd9fd458566653f758b (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(21,6-21,77); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_5a98a4444859dfd9fd458566653f758b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a98a4444859dfd9fd458566653f758b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a98a4444859dfd9fd458566653f758b))
  :named refinement_kinding_Tm_refine_5a98a4444859dfd9fd458566653f758b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(21,6-21,77); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a98a4444859dfd9fd458566653f758b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x4))
      ;; def=PulseCore.BaseHeapSig.fst(21,28-21,47); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
      (= @x5 (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x4))
      ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x6) @x3))
      ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x7) @x4))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5a98a4444859dfd9fd458566653f758b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5a98a4444859dfd9fd458566653f758b))
  :named refinement_interpretation_Tm_refine_5a98a4444859dfd9fd458566653f758b))
; haseq for Tm_refine_5a98a4444859dfd9fd458566653f758b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(21,6-21,77); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_5a98a4444859dfd9fd458566653f758b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_5a98a4444859dfd9fd458566653f758b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5a98a4444859dfd9fd458566653f758b))
  :named haseqTm_refine_5a98a4444859dfd9fd458566653f758b))






(declare-fun Tm_refine_c9bd2939a01e9884a4ed05736e112c16 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c9bd2939a01e9884a4ed05736e112c16))
  :named refinement_kinding_Tm_refine_c9bd2939a01e9884a4ed05736e112c16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3))
          ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x7))
          ;; def=PulseCore.BaseHeapSig.fst(21,28-21,47); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (= @x4 (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x7))
          ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x3))
          ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x6) @x7)))
         ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (ApplyTT
           (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x5 @x6))
           @x4)))
        :qid refinement_interpretation_Tm_refine_c9bd2939a01e9884a4ed05736e112c16.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c9bd2939a01e9884a4ed05736e112c16))
  :named refinement_interpretation_Tm_refine_c9bd2939a01e9884a4ed05736e112c16))
; haseq for Tm_refine_c9bd2939a01e9884a4ed05736e112c16
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c9bd2939a01e9884a4ed05736e112c16))
  :named haseqTm_refine_c9bd2939a01e9884a4ed05736e112c16))
; x: mem   -> squash (forall (m1: mem{disjoint_mem x m1}).           disjoint_mem x m1 /\ m == join_mem x m1 /\ interp p x /\ interp q m1 ==>           interp (star p q) m)
(declare-fun Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc (Universe Term Term Term) Term)
; kinding_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,25-13,28); use=PulseCore.BaseHeapSig.fsti(13,25-13,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))
  :named kinding_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,25-13,28); use=PulseCore.BaseHeapSig.fsti(13,25-13,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))
; interpretation_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,25-13,28); use=PulseCore.BaseHeapSig.fsti(13,25-13,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(13,25-13,28); use=PulseCore.BaseHeapSig.fsti(13,25-13,28)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_c9bd2939a01e9884a4ed05736e112c16 @u1 @x5 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc @u1 @x2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc))




(declare-fun Tm_refine_3519208e75942f0a03ebb83de19e7ae8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3519208e75942f0a03ebb83de19e7ae8))
  :named refinement_kinding_Tm_refine_3519208e75942f0a03ebb83de19e7ae8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x6))
             ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(21,6-21,24); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (PulseCore.BaseHeapSig.disjoint_mem @u2 @x6 @x7))
             ;; def=PulseCore.BaseHeapSig.fst(21,28-21,47); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (= @x3 (PulseCore.BaseHeapSig.join_mem @u2 @x6 @x7))
             ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(21,51-21,62); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x6))
             ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(21,66-21,77); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x7)))
            ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
            (Valid
             ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (ApplyTT
              (ApplyTT
               (PulseCore.BaseHeapSig.interp@tok @u2)
               (PulseCore.BaseHeapSig.star @u2 @x4 @x5))
              @x3)))
           :qid refinement_interpretation_Tm_refine_3519208e75942f0a03ebb83de19e7ae8.2)))
        :qid refinement_interpretation_Tm_refine_3519208e75942f0a03ebb83de19e7ae8.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3519208e75942f0a03ebb83de19e7ae8))
  :named refinement_interpretation_Tm_refine_3519208e75942f0a03ebb83de19e7ae8))
; haseq for Tm_refine_3519208e75942f0a03ebb83de19e7ae8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3519208e75942f0a03ebb83de19e7ae8))
  :named haseqTm_refine_3519208e75942f0a03ebb83de19e7ae8))









; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop)
;   (q: PulseCore.BaseHeapSig.slprop)
;   (m: PulseCore.BaseHeapSig.mem).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m <==>
;           (exists (m0: PulseCore.BaseHeapSig.mem)
;               (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;               PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\ m == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;               PulseCore.BaseHeapSig.interp p m0 /\ PulseCore.BaseHeapSig.interp q m1)) ==>
;         p pure_result) ==>
;     (forall (m0: PulseCore.BaseHeapSig.mem) (m1: PulseCore.BaseHeapSig.mem).
;         PulseCore.BaseHeapSig.disjoint_mem m0 m1 == PulseCore.Heap2.disjoint m0 m1) /\
;     (forall (pure_result: Prims.unit).
;         (forall (m0: PulseCore.BaseHeapSig.mem) (m1: PulseCore.BaseHeapSig.mem).
;             PulseCore.BaseHeapSig.disjoint_mem m0 m1 == PulseCore.Heap2.disjoint m0 m1) ==>
;         (forall (_: Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m)).
;             (* - Could not prove post-condition *)
;             PulseCore.Heap2.interp (PulseCore.Heap2.star p q) m /\
;             (forall (any_result: PulseCore.BaseHeapSig.mem).
;                 m == any_result ==>
;                 PulseCore.Heap2.interp (PulseCore.Heap2.star p q) m /\
;                 (forall (pure_result: Prims.unit).
;                     (exists (hl: PulseCore.Heap2.heap)
;                         (hr: h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint hl h1}).
;                         PulseCore.Heap2.disjoint hl hr /\ m == PulseCore.Heap2.join hl hr /\
;                         PulseCore.Heap2.interp p hl /\ PulseCore.Heap2.interp q hr) ==>
;                     (exists (m0: PulseCore.BaseHeapSig.mem)
;                         (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                         PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                         m == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;                         PulseCore.BaseHeapSig.interp p m0 /\ PulseCore.BaseHeapSig.interp q m1)))) /\
;         (forall (any_result:
;             (_: Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m)
;                 -> Prims.squash (exists (m0: PulseCore.BaseHeapSig.mem)
;                         (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                         PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                         m == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;                         PulseCore.BaseHeapSig.interp p m0 /\ PulseCore.BaseHeapSig.interp q m1)))
;             (any_result:
;             Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m ==>
;                 (exists (m0: PulseCore.BaseHeapSig.mem)
;                     (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                     PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                     m == PulseCore.BaseHeapSig.join_mem m0 m1 /\ PulseCore.BaseHeapSig.interp p m0 /\
;                     PulseCore.BaseHeapSig.interp q m1)))
;             (any_result:
;             Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m ==>
;                 (exists (m0: PulseCore.BaseHeapSig.mem)
;                     (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                     PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                     m == PulseCore.BaseHeapSig.join_mem m0 m1 /\ PulseCore.BaseHeapSig.interp p m0 /\
;                     PulseCore.BaseHeapSig.interp q m1))).
;             (forall (m0: PulseCore.BaseHeapSig.mem).
;                 (* - Could not prove post-condition *)
;                 forall (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                   (* - Could not prove post-condition *)
;                   forall (_:
;                     Prims.squash (PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                         m == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;                         PulseCore.BaseHeapSig.interp p m0 /\ PulseCore.BaseHeapSig.interp q m1)).
;                     (* - Could not prove post-condition *)
;                     PulseCore.Heap2.interp p m0 /\
;                     (forall (any_result: PulseCore.BaseHeapSig.mem).
;                         m0 == any_result ==>
;                         (PulseCore.BaseHeapSig.disjoint_mem m0 m1 ==> PulseCore.Heap2.interp q m1) /\
;                         (forall (any_result:
;                             m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1})
;                           .
;                             m1 == any_result ==>
;                             PulseCore.Heap2.disjoint m0 m1 /\
;                             (forall (pure_result: Prims.unit).
;                                 PulseCore.Heap2.interp (PulseCore.Heap2.star p q)
;                                   (PulseCore.Heap2.join m0 m1) ==>
;                                 PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m)))) /\
;             (forall (any_result:
;                 (x: PulseCore.BaseHeapSig.mem
;                     -> Prims.squash (forall (m1:
;                             PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                             PulseCore.BaseHeapSig.disjoint_mem x m1 /\
;                             m == PulseCore.BaseHeapSig.join_mem x m1 /\
;                             PulseCore.BaseHeapSig.interp p x /\ PulseCore.BaseHeapSig.interp q m1 ==>
;                             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m)))
;                 (any_result:
;                 Prims.squash (forall (x: PulseCore.BaseHeapSig.mem)
;                       (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                       PulseCore.BaseHeapSig.disjoint_mem x m1 /\
;                       m == PulseCore.BaseHeapSig.join_mem x m1 /\ PulseCore.BaseHeapSig.interp p x /\
;                       PulseCore.BaseHeapSig.interp q m1 ==>
;                       PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m))
;                 (any_result:
;                 Prims.squash (forall (x: PulseCore.BaseHeapSig.mem)
;                       (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                       PulseCore.BaseHeapSig.disjoint_mem x m1 /\
;                       m == PulseCore.BaseHeapSig.join_mem x m1 /\ PulseCore.BaseHeapSig.interp p x /\
;                       PulseCore.BaseHeapSig.interp q m1 ==>
;                       PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) m)).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_equiv’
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
       (HasType @x0 (PulseCore.BaseHeapSig.slprop a))
       (HasType @x1 (PulseCore.BaseHeapSig.slprop a))
       (HasType @x2 (PulseCore.BaseHeapSig.mem a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
               (iff
                ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                (Valid
                 ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                 (ApplyTT
                  (ApplyTT
                   (PulseCore.BaseHeapSig.interp@tok a)
                   (PulseCore.BaseHeapSig.star a @x0 @x1))
                  @x2))
                ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                (exists ((@x5 Term) (@x6 Term))
                 (! (and
                   (HasType @x5 (PulseCore.BaseHeapSig.mem a))
                   (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 a @x5))
                   ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                    (PulseCore.BaseHeapSig.disjoint_mem a @x5 @x6))
                   ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                   (= @x2 (PulseCore.BaseHeapSig.join_mem a @x5 @x6))
                   ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                    (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok a) @x0) @x5))
                   ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                    (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok a) @x1) @x6)))
                  :qid @query.3)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(16,9-16,75); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
          (forall ((@x4 Term) (@x5 Term))
           (! (implies
             (and
              (HasType @x4 (PulseCore.BaseHeapSig.mem a))
              (HasType @x5 (PulseCore.BaseHeapSig.mem a)))
             ;; def=PulseCore.BaseHeapSig.fst(16,35-16,74); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
             (or
              label_3
              ;; def=PulseCore.BaseHeapSig.fst(16,35-16,74); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
              (= (PulseCore.BaseHeapSig.disjoint_mem a @x4 @x5) (PulseCore.Heap2.disjoint a @x4 @x5))))
            :qid @query.4))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=PulseCore.BaseHeapSig.fst(16,9-16,75); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
              (forall ((@x5 Term) (@x6 Term))
               (! (implies
                 (and
                  (HasType @x5 (PulseCore.BaseHeapSig.mem a))
                  (HasType @x6 (PulseCore.BaseHeapSig.mem a)))
                 ;; def=PulseCore.BaseHeapSig.fst(16,35-16,74); use=PulseCore.BaseHeapSig.fst(16,2-16,8)
                 (=
                  (PulseCore.BaseHeapSig.disjoint_mem a @x5 @x6)
                  (PulseCore.Heap2.disjoint a @x5 @x6)))
                :qid @query.6)))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
             (and
              ;; def=PulseCore.BaseHeapSig.fst(16,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (forall ((@x5 Term))
               (! (implies
                 (HasType
                  @x5
                  (Prims.squash
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok a)
                     (PulseCore.BaseHeapSig.star a @x0 @x1))
                    @x2)))
                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                 (and
                  ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(19,21-19,22)
                  (or
                   label_4
                   ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(19,21-19,22)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(19,21-19,22)
                    (PulseCore.Heap2.interp a (PulseCore.Heap2.star a @x0 @x1) @x2)))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (PulseCore.BaseHeapSig.mem a))
                      ;; def=PulseCore.Heap2.fsti(297,28-297,29); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                      (= @x2 @x6))
                     ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                     (and
                      ;; def=PulseCore.Heap2.fsti(299,16-299,37); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                      (or
                       label_5
                       ;; def=PulseCore.Heap2.fsti(299,16-299,37); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                       (Valid
                        ;; def=PulseCore.Heap2.fsti(299,16-299,37); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                        (PulseCore.Heap2.interp a (PulseCore.Heap2.star a @x0 @x1) @x2)))
                      ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.unit)
                          ;; def=PulseCore.Heap2.fsti(300,13-304,17); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                          (exists ((@x8 Term) (@x9 Term))
                           (! (and
                             (HasType @x8 (PulseCore.Heap2.heap a))
                             (HasType @x9 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c a @x8))
                             ;; def=PulseCore.Heap2.fsti(301,6-301,20); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(301,6-301,20); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                              (PulseCore.Heap2.disjoint a @x8 @x9))
                             ;; def=PulseCore.Heap2.fsti(302,6-302,21); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                             (= @x2 (PulseCore.Heap2.join a @x8 @x9))
                             ;; def=PulseCore.Heap2.fsti(303,6-303,17); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(303,6-303,17); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                              (PulseCore.Heap2.interp a @x0 @x8))
                             ;; def=PulseCore.Heap2.fsti(304,6-304,17); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(304,6-304,17); use=PulseCore.BaseHeapSig.fst(19,7-19,16)
                              (PulseCore.Heap2.interp a @x1 @x9)))
                            :qid @query.10)))
                         ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                         (or
                          label_6
                          ;; def=PulseCore.BaseHeapSig.fst(18,6-18,91); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                          (exists ((@x8 Term) (@x9 Term))
                           (! (and
                             (HasType @x8 (PulseCore.BaseHeapSig.mem a))
                             (HasType @x9 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 a @x8))
                             ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                             (Valid
                              ;; def=PulseCore.BaseHeapSig.fst(18,20-18,38); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                              (PulseCore.BaseHeapSig.disjoint_mem a @x8 @x9))
                             ;; def=PulseCore.BaseHeapSig.fst(18,42-18,61); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                             (= @x2 (PulseCore.BaseHeapSig.join_mem a @x8 @x9))
                             ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                             (Valid
                              ;; def=PulseCore.BaseHeapSig.fst(18,65-18,76); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                              (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok a) @x0) @x8))
                             ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                             (Valid
                              ;; def=PulseCore.BaseHeapSig.fst(18,80-18,91); use=PulseCore.BaseHeapSig.fst(19,4-19,22)
                              (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok a) @x1) @x9)))
                            :qid @query.11))))
                        :qid @query.9))))
                    :qid @query.8))))
                :qid @query.7))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (Tm_arrow_f1b1b127adc140285a133bd7ef20cd66 a @x0 @x1 @x2))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_e5343911fce7430d2fb21e6146f6c631 a @x0 @x1 @x2))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 (Tm_refine_e5343911fce7430d2fb21e6146f6c631 a @x0 @x1 @x2))
                       ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                       (and
                        ;; def=PulseCore.BaseHeapSig.fst(16,2-24,27); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 (PulseCore.BaseHeapSig.mem a))
                           ;; def=PulseCore.BaseHeapSig.fst(20,2-24,27); use=PulseCore.BaseHeapSig.fst(20,2-24,27)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 a @x8))
                              ;; def=PulseCore.BaseHeapSig.fst(23,4-24,27); use=PulseCore.BaseHeapSig.fst(23,4-24,27)
                              (forall ((@x10 Term))
                               (! (implies
                                 (HasType
                                  @x10
                                  (Tm_refine_5a98a4444859dfd9fd458566653f758b a @x8 @x9 @x2 @x0 @x1))
                                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                 (and
                                  ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,22-24,24)
                                  (or
                                   label_7
                                   ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,22-24,24)
                                   (Valid
                                    ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,22-24,24)
                                    (PulseCore.Heap2.interp a @x0 @x8)))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 (PulseCore.BaseHeapSig.mem a))
                                      ;; def=PulseCore.Heap2.fsti(292,29-292,31); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                      (= @x8 @x11))
                                     ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                     (and
                                      (implies
                                       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(24,25-24,27)
                                       (Valid
                                        ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(24,25-24,27)
                                        (PulseCore.BaseHeapSig.disjoint_mem a @x8 @x9))
                                       ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,25-24,27)
                                       (or
                                        label_8
                                        ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,25-24,27)
                                        (Valid
                                         ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(24,25-24,27)
                                         (PulseCore.Heap2.interp a @x1 @x9))))
                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x12
                                           (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 a @x8))
                                          ;; def=PulseCore.Heap2.fsti(292,42-292,44); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                          (= @x9 @x12))
                                         ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                         (and
                                          ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                          (or
                                           label_9
                                           ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                           (Valid
                                            ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                            (PulseCore.Heap2.disjoint a @x8 @x9)))
                                          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 Prims.unit)
                                              ;; def=PulseCore.Heap2.fsti(295,15-295,47); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                              (Valid
                                               ;; def=PulseCore.Heap2.fsti(295,15-295,47); use=PulseCore.BaseHeapSig.fst(24,7-24,17)
                                               (PulseCore.Heap2.interp
                                                a
                                                (PulseCore.Heap2.star a @x0 @x1)
                                                (PulseCore.Heap2.join a @x8 @x9))))
                                             ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                             (or
                                              label_10
                                              ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                              (Valid
                                               ;; def=PulseCore.BaseHeapSig.fst(22,8-22,29); use=PulseCore.BaseHeapSig.fst(24,4-24,27)
                                               (ApplyTT
                                                (ApplyTT
                                                 (PulseCore.BaseHeapSig.interp@tok a)
                                                 (PulseCore.BaseHeapSig.star a @x0 @x1))
                                                @x2))))
                                            :qid @query.20))))
                                        :qid @query.19))))
                                    :qid @query.18))))
                                :qid @query.17)))
                             :qid @query.16)))
                          :qid @query.15))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 (Tm_arrow_2a6047d060beb9460b3d38f9bc9c78bc a @x2 @x0 @x1))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType
                               @x9
                               (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 a @x2 @x0 @x1))
                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                              (forall ((@x10 Term))
                               (! (implies
                                 (HasType
                                  @x10
                                  (Tm_refine_3519208e75942f0a03ebb83de19e7ae8 a @x2 @x0 @x1))
                                 ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                                 (Valid
                                  ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(16,2-24,27)
                                  (ApplyTT @x3 @x10)))
                                :qid @query.23)))
                             :qid @query.22)))
                          :qid @query.21))))
                      :qid @query.14)))
                   :qid @query.13)))
                :qid @query.12))))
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

; QUERY ID: (PulseCore.BaseHeapSig.star_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun PulseCore.Heap2.equiv (Universe Term Term) Term)
(declare-fun Tm_abs_330d8b9e4936657fd26002b3c12dde4a (Universe Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
; Equation for PulseCore.Heap2.equiv
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(177,4-177,9); use=PulseCore.Heap2.fsti(177,4-177,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.equiv @u0 @x1 @x2)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.Heap2.heap @u0)
      (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap2.equiv @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Heap2.equiv))
  :named defn_equation_PulseCore.Heap2.equiv))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; Equation for PulseCore.Heap2.equiv
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(177,4-177,9); use=PulseCore.Heap2.fsti(177,4-177,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Heap2.equiv @u0 @x1 @x2))
     ;; def=PulseCore.Heap2.fsti(178,2-178,40); use=PulseCore.Heap2.fsti(178,2-178,40)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (PulseCore.Heap2.heap @u0))
        ;; def=PulseCore.Heap2.fsti(178,12-178,40); use=PulseCore.Heap2.fsti(178,12-178,40)
        (iff
         ;; def=PulseCore.Heap2.fsti(178,12-178,23); use=PulseCore.Heap2.fsti(178,12-178,23)
         (Valid
          ;; def=PulseCore.Heap2.fsti(178,12-178,23); use=PulseCore.Heap2.fsti(178,12-178,23)
          (PulseCore.Heap2.interp @u0 @x1 @x3))
         ;; def=PulseCore.Heap2.fsti(178,29-178,40); use=PulseCore.Heap2.fsti(178,29-178,40)
         (Valid
          ;; def=PulseCore.Heap2.fsti(178,29-178,40); use=PulseCore.Heap2.fsti(178,29-178,40)
          (PulseCore.Heap2.interp @u0 @x2 @x3))))
       :qid equation_PulseCore.Heap2.equiv.1)))
    :pattern ((PulseCore.Heap2.equiv @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.equiv))
  :named equation_PulseCore.Heap2.equiv))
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
; interpretation_Tm_abs_330d8b9e4936657fd26002b3c12dde4a
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(178,2-178,40); use=PulseCore.Heap2.fsti(178,2-178,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u1 @x2 @x3) @x0)
     (Prims.l_iff (PulseCore.Heap2.interp @u1 @x2 @x0) (PulseCore.Heap2.interp @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_330d8b9e4936657fd26002b3c12dde4a))
  :named interpretation_Tm_abs_330d8b9e4936657fd26002b3c12dde4a))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(178,2-178,40); use=PulseCore.Heap2.fsti(178,2-178,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap2.heap @u0)
       (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u0 @x1 @x2)))
     ;; def=PulseCore.Heap2.fsti(178,2-178,40); use=PulseCore.Heap2.fsti(178,2-178,40)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (PulseCore.Heap2.heap @u0))
        ;; def=PulseCore.Heap2.fsti(178,12-178,40); use=PulseCore.Heap2.fsti(178,12-178,40)
        (iff
         ;; def=PulseCore.Heap2.fsti(178,12-178,23); use=PulseCore.Heap2.fsti(178,12-178,23)
         (Valid
          ;; def=PulseCore.Heap2.fsti(178,12-178,23); use=PulseCore.Heap2.fsti(178,12-178,23)
          (PulseCore.Heap2.interp @u0 @x1 @x3))
         ;; def=PulseCore.Heap2.fsti(178,29-178,40); use=PulseCore.Heap2.fsti(178,29-178,40)
         (Valid
          ;; def=PulseCore.Heap2.fsti(178,29-178,40); use=PulseCore.Heap2.fsti(178,29-178,40)
          (PulseCore.Heap2.interp @u0 @x2 @x3))))
       :qid l_quant_interp_f46259ee57403959703e4144d1f0c1e6.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u0 @x1 @x2))))
    :qid l_quant_interp_f46259ee57403959703e4144d1f0c1e6))
  :named l_quant_interp_f46259ee57403959703e4144d1f0c1e6))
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
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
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
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(177,4-177,9); use=PulseCore.Heap2.fsti(177,4-177,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.slprop @u0)))
     (HasType (PulseCore.Heap2.equiv @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.equiv @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.equiv))
  :named typing_PulseCore.Heap2.equiv))
; typing_Tm_abs_330d8b9e4936657fd26002b3c12dde4a
;;; Fact-ids: Name PulseCore.Heap2.equiv; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(178,2-178,40); use=PulseCore.Heap2.fsti(178,2-178,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_330d8b9e4936657fd26002b3c12dde4a @u0 @x1 @x2))
    :qid typing_Tm_abs_330d8b9e4936657fd26002b3c12dde4a))
  :named typing_Tm_abs_330d8b9e4936657fd26002b3c12dde4a))
(push) ;; push{1
; universe local constant
(declare-fun uu___65 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_2684ff758e5b6b394e7b6fde20be3031))
  :named @kick_partial_app_2684ff758e5b6b394e7b6fde20be3031))
(declare-fun Tm_refine_cc054264f0151679cd916d76ae797007 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(29,12-29,53); use=PulseCore.BaseHeapSig.fst(29,12-29,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_cc054264f0151679cd916d76ae797007 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cc054264f0151679cd916d76ae797007 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cc054264f0151679cd916d76ae797007))
  :named refinement_kinding_Tm_refine_cc054264f0151679cd916d76ae797007))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(29,12-29,53); use=PulseCore.BaseHeapSig.fst(29,12-29,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cc054264f0151679cd916d76ae797007 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(29,12-29,53); use=PulseCore.BaseHeapSig.fst(29,12-29,53)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.Heap2.heap @u2))
         ;; def=PulseCore.BaseHeapSig.fst(29,23-29,52); use=PulseCore.BaseHeapSig.fst(29,23-29,52)
         (iff
          ;; def=PulseCore.BaseHeapSig.fst(29,23-29,36); use=PulseCore.BaseHeapSig.fst(29,23-29,36)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(29,23-29,36); use=PulseCore.BaseHeapSig.fst(29,23-29,36)
           (PulseCore.Heap2.interp @u2 @x3 @x5))
          ;; def=PulseCore.BaseHeapSig.fst(29,42-29,52); use=PulseCore.BaseHeapSig.fst(29,42-29,52)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(29,42-29,52); use=PulseCore.BaseHeapSig.fst(29,42-29,52)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x5))))
        :qid refinement_interpretation_Tm_refine_cc054264f0151679cd916d76ae797007.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cc054264f0151679cd916d76ae797007 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_cc054264f0151679cd916d76ae797007))
  :named refinement_interpretation_Tm_refine_cc054264f0151679cd916d76ae797007))
; haseq for Tm_refine_cc054264f0151679cd916d76ae797007
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(29,12-29,53); use=PulseCore.BaseHeapSig.fst(29,12-29,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cc054264f0151679cd916d76ae797007 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cc054264f0151679cd916d76ae797007 @u0 @x1 @x2))))
    :qid haseqTm_refine_cc054264f0151679cd916d76ae797007))
  :named haseqTm_refine_cc054264f0151679cd916d76ae797007))



; _: squash (forall (c: H2.heap). H2.interp p c <==> interp q c) -> squash (p == q)
(declare-fun Tm_arrow_4663527aabe362a2b60211844db49194 (Universe Term Term) Term)
; kinding_Tm_arrow_4663527aabe362a2b60211844db49194
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_4663527aabe362a2b60211844db49194 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_4663527aabe362a2b60211844db49194 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_4663527aabe362a2b60211844db49194))
  :named kinding_Tm_arrow_4663527aabe362a2b60211844db49194))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4663527aabe362a2b60211844db49194 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4663527aabe362a2b60211844db49194 @u2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_4663527aabe362a2b60211844db49194))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_4663527aabe362a2b60211844db49194))
; interpretation_Tm_arrow_4663527aabe362a2b60211844db49194
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4663527aabe362a2b60211844db49194 @u1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_cc054264f0151679cd916d76ae797007 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_5aa920a17995d0f61a4f940906701385 @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_4663527aabe362a2b60211844db49194.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4663527aabe362a2b60211844db49194 @u1 @x2 @x3)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_4663527aabe362a2b60211844db49194))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_4663527aabe362a2b60211844db49194))

(declare-fun Tm_refine_1ccbd7720f94f9090352d9169ca951b3 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ccbd7720f94f9090352d9169ca951b3))
  :named refinement_kinding_Tm_refine_1ccbd7720f94f9090352d9169ca951b3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
      (implies
       ;; def=PulseCore.BaseHeapSig.fst(29,12-29,53); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (PulseCore.Heap2.heap @u2))
          ;; def=PulseCore.BaseHeapSig.fst(29,23-29,52); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
          (iff
           ;; def=PulseCore.BaseHeapSig.fst(29,23-29,36); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
           (Valid
            ;; def=PulseCore.BaseHeapSig.fst(29,23-29,36); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
            (PulseCore.Heap2.interp @u2 @x3 @x5))
           ;; def=PulseCore.BaseHeapSig.fst(29,42-29,52); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
           (Valid
            ;; def=PulseCore.BaseHeapSig.fst(29,42-29,52); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
            (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x5))))
         :qid refinement_interpretation_Tm_refine_1ccbd7720f94f9090352d9169ca951b3.1))
       ;; def=PulseCore.BaseHeapSig.fst(29,58-29,64); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
       (= @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ccbd7720f94f9090352d9169ca951b3))
  :named refinement_interpretation_Tm_refine_1ccbd7720f94f9090352d9169ca951b3))
; haseq for Tm_refine_1ccbd7720f94f9090352d9169ca951b3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 @u0 @x1 @x2))))
    :qid haseqTm_refine_1ccbd7720f94f9090352d9169ca951b3))
  :named haseqTm_refine_1ccbd7720f94f9090352d9169ca951b3))




; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop) (q: PulseCore.BaseHeapSig.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         ((forall (c: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp p c <==> PulseCore.BaseHeapSig.interp q c) ==>
;           p == q) ==>
;         p pure_result) ==>
;     (forall (_:
;         Prims.squash (forall (c: PulseCore.Heap2.heap).
;               PulseCore.Heap2.interp p c <==> PulseCore.BaseHeapSig.interp q c)).
;         (* - Could not prove post-condition *)
;         PulseCore.Heap2.equiv p q /\ (forall (pure_result: Prims.unit). p == q ==> p == q)) /\
;     (forall (any_result:
;         (
;               _:
;                 Prims.squash (forall (c: PulseCore.Heap2.heap).
;                       PulseCore.Heap2.interp p c <==> PulseCore.BaseHeapSig.interp q c)
;             -> Prims.squash (p == q)))
;         (any_result:
;         Prims.squash ((forall (c: PulseCore.Heap2.heap).
;                 PulseCore.Heap2.interp p c <==> PulseCore.BaseHeapSig.interp q c) ==>
;             p == q))
;         (any_result:
;         Prims.squash ((forall (c: PulseCore.Heap2.heap).
;                 PulseCore.Heap2.interp p c <==> PulseCore.BaseHeapSig.interp q c) ==>
;             p == q)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_extensionality’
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
      (and
       (HasType @x0 (PulseCore.BaseHeapSig.slprop uu___65))
       (HasType @x1 (PulseCore.BaseHeapSig.slprop uu___65)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (implies
               ;; def=PulseCore.BaseHeapSig.fst(27,9-27,47); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 (PulseCore.BaseHeapSig.mem uu___65))
                  ;; def=PulseCore.BaseHeapSig.fst(27,20-27,46); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                  (iff
                   ;; def=PulseCore.BaseHeapSig.fst(27,20-27,30); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(27,20-27,30); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                    (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___65) @x0) @x4))
                   ;; def=PulseCore.BaseHeapSig.fst(27,36-27,46); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(27,36-27,46); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                    (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___65) @x1) @x4))))
                 :qid @query.3))
               ;; def=PulseCore.BaseHeapSig.fst(27,52-27,58); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
               (or
                label_2
                ;; def=PulseCore.BaseHeapSig.fst(27,52-27,58); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                (= @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(29,2-30,30); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_refine_cc054264f0151679cd916d76ae797007 uu___65 @x0 @x1))
             ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
             (and
              ;; def=PulseCore.Heap2.fsti(185,14-185,25); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
              (or
               label_3
               ;; def=PulseCore.Heap2.fsti(185,14-185,25); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
               (Valid
                ;; def=PulseCore.Heap2.fsti(185,14-185,25); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
                (PulseCore.Heap2.equiv uu___65 @x0 @x1)))
              ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.unit)
                  ;; def=PulseCore.Heap2.fsti(186,13-186,19); use=PulseCore.BaseHeapSig.fst(30,5-30,26)
                  (= @x0 @x1))
                 ;; def=PulseCore.BaseHeapSig.fst(29,58-29,64); use=PulseCore.BaseHeapSig.fst(30,2-30,30)
                 (or
                  label_4
                  ;; def=PulseCore.BaseHeapSig.fst(29,58-29,64); use=PulseCore.BaseHeapSig.fst(30,2-30,30)
                  (= @x0 @x1)))
                :qid @query.5))))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_arrow_4663527aabe362a2b60211844db49194 uu___65 @x0 @x1))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 uu___65 @x0 @x1))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_refine_1ccbd7720f94f9090352d9169ca951b3 uu___65 @x0 @x1))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(29,2-30,30)
                    (ApplyTT @x2 @x5)))
                  :qid @query.8)))
               :qid @query.7)))
            :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.BaseHeapSig.slprop_extensionality, 1)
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
; universe local constant
(declare-fun uu___50 () Universe)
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
(declare-fun Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
  :named refinement_kinding_Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(36,37-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
         (iff
          ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x4))
          ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x4 @x3))))
        :qid refinement_interpretation_Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
  :named refinement_interpretation_Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
; haseq for Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u0 @x1))))
    :qid haseqTm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
  :named haseqTm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa))
; x: mem -> squash (forall (b: mem). disjoint_mem x b <==> disjoint_mem b x)
(declare-fun Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 (Universe) Term)
; kinding_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,27-36,34); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
  :named kinding_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,27-36,34); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u2)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
; interpretation_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(36,27-36,34); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fst(36,27-36,34); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_f3e1c591bb8bc7f2d52e40bffd0817fa @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_9ef01e8b668f856c7da3f77c887fe888))
(declare-fun Tm_refine_5403c27fca5d734410590e29156562c5 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_5403c27fca5d734410590e29156562c5 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5403c27fca5d734410590e29156562c5 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5403c27fca5d734410590e29156562c5))
  :named refinement_kinding_Tm_refine_5403c27fca5d734410590e29156562c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5403c27fca5d734410590e29156562c5 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
            ;; def=PulseCore.BaseHeapSig.fst(36,37-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
            (iff
             ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
              (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x4))
             ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
              (PulseCore.BaseHeapSig.disjoint_mem @u2 @x4 @x3))))
           :qid refinement_interpretation_Tm_refine_5403c27fca5d734410590e29156562c5.2)))
        :qid refinement_interpretation_Tm_refine_5403c27fca5d734410590e29156562c5.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5403c27fca5d734410590e29156562c5 @u2)))
    :qid refinement_interpretation_Tm_refine_5403c27fca5d734410590e29156562c5))
  :named refinement_interpretation_Tm_refine_5403c27fca5d734410590e29156562c5))
; haseq for Tm_refine_5403c27fca5d734410590e29156562c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5403c27fca5d734410590e29156562c5 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5403c27fca5d734410590e29156562c5 @u0))))
    :qid haseqTm_refine_5403c27fca5d734410590e29156562c5))
  :named haseqTm_refine_5403c27fca5d734410590e29156562c5))



; _: squash (disjoint_mem h0 h1) -> prop
(declare-fun Tm_arrow_04286952f88e2496bae3cb85c294f449 (Universe Term Term) Term)
; kinding_Tm_arrow_04286952f88e2496bae3cb85c294f449
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_04286952f88e2496bae3cb85c294f449))
  :named kinding_Tm_arrow_04286952f88e2496bae3cb85c294f449))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_04286952f88e2496bae3cb85c294f449))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_04286952f88e2496bae3cb85c294f449))
; interpretation_Tm_arrow_04286952f88e2496bae3cb85c294f449
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fsti(124,11-124,27); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash (PulseCore.BaseHeapSig.disjoint_mem @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_04286952f88e2496bae3cb85c294f449.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u1 @x2 @x3)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_04286952f88e2496bae3cb85c294f449))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_04286952f88e2496bae3cb85c294f449))

(declare-fun Tm_abs_c85f70b488713883dd7944676db197c8 (Universe Term Term) Term)
; typing_Tm_abs_c85f70b488713883dd7944676db197c8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_c85f70b488713883dd7944676db197c8 @u0 @x1 @x2)
     (Tm_arrow_04286952f88e2496bae3cb85c294f449 @u0 @x1 @x2))
    :pattern ((Tm_abs_c85f70b488713883dd7944676db197c8 @u0 @x1 @x2))
    :qid typing_Tm_abs_c85f70b488713883dd7944676db197c8))
  :named typing_Tm_abs_c85f70b488713883dd7944676db197c8))
; interpretation_Tm_abs_c85f70b488713883dd7944676db197c8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_c85f70b488713883dd7944676db197c8 @u1 @x2 @x3) @x0)
     (Prims.l_and
      (PulseCore.BaseHeapSig.disjoint_mem @u1 @x3 @x2)
      (Prims.eq2
       (U_succ @u1)
       (PulseCore.BaseHeapSig.mem @u1)
       (PulseCore.BaseHeapSig.join_mem @u1 @x2 @x3)
       (PulseCore.BaseHeapSig.join_mem @u1 @x3 @x2))))
    :pattern ((ApplyTT (Tm_abs_c85f70b488713883dd7944676db197c8 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_c85f70b488713883dd7944676db197c8))
  :named interpretation_Tm_abs_c85f70b488713883dd7944676db197c8))

(declare-fun Tm_abs_504b21ee3c1593a3f3dd01b464180285 (Universe Term) Term)
; typing_Tm_abs_504b21ee3c1593a3f3dd01b464180285
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,39-37,116); use=PulseCore.BaseHeapSig.fst(37,39-37,116)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u0 @x1)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u0 @x1))
    :qid typing_Tm_abs_504b21ee3c1593a3f3dd01b464180285))
  :named typing_Tm_abs_504b21ee3c1593a3f3dd01b464180285))
; interpretation_Tm_abs_504b21ee3c1593a3f3dd01b464180285
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,39-37,116); use=PulseCore.BaseHeapSig.fst(37,39-37,116)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u1 @x2) @x0)
     (Prims.l_imp
      (PulseCore.BaseHeapSig.disjoint_mem @u1 @x2 @x0)
      (Prims.l_and
       (PulseCore.BaseHeapSig.disjoint_mem @u1 @x0 @x2)
       (Prims.eq2
        (U_succ @u1)
        (PulseCore.BaseHeapSig.mem @u1)
        (PulseCore.BaseHeapSig.join_mem @u1 @x2 @x0)
        (PulseCore.BaseHeapSig.join_mem @u1 @x0 @x2)))))
    :pattern ((ApplyTT (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_504b21ee3c1593a3f3dd01b464180285))
  :named interpretation_Tm_abs_504b21ee3c1593a3f3dd01b464180285))
(declare-fun Tm_refine_57b4e31e251059af2409d8cc32a1242d (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_57b4e31e251059af2409d8cc32a1242d))
  :named refinement_kinding_Tm_refine_57b4e31e251059af2409d8cc32a1242d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
          ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x4)))
         ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
           (PulseCore.BaseHeapSig.disjoint_mem @u2 @x4 @x3))
          ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
          (=
           (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x4)
           (PulseCore.BaseHeapSig.join_mem @u2 @x4 @x3))))
        :qid refinement_interpretation_Tm_refine_57b4e31e251059af2409d8cc32a1242d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_57b4e31e251059af2409d8cc32a1242d))
  :named refinement_interpretation_Tm_refine_57b4e31e251059af2409d8cc32a1242d))
; haseq for Tm_refine_57b4e31e251059af2409d8cc32a1242d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u0 @x1))))
    :qid haseqTm_refine_57b4e31e251059af2409d8cc32a1242d))
  :named haseqTm_refine_57b4e31e251059af2409d8cc32a1242d))
; x: mem   -> squash (forall (h1: mem).           disjoint_mem x h1 ==> disjoint_mem h1 x /\ join_mem x h1 == join_mem h1 x)
(declare-fun Tm_arrow_30d61967f205007a79fe97090178c183 (Universe) Term)
; kinding_Tm_arrow_30d61967f205007a79fe97090178c183
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,29-37,36); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_30d61967f205007a79fe97090178c183 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_30d61967f205007a79fe97090178c183 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_30d61967f205007a79fe97090178c183))
  :named kinding_Tm_arrow_30d61967f205007a79fe97090178c183))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,29-37,36); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_30d61967f205007a79fe97090178c183 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_30d61967f205007a79fe97090178c183 @u2)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_30d61967f205007a79fe97090178c183))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_30d61967f205007a79fe97090178c183))
; interpretation_Tm_arrow_30d61967f205007a79fe97090178c183
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,29-37,36); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_30d61967f205007a79fe97090178c183 @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fst(37,29-37,36); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_57b4e31e251059af2409d8cc32a1242d @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_30d61967f205007a79fe97090178c183.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_30d61967f205007a79fe97090178c183 @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_30d61967f205007a79fe97090178c183))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_30d61967f205007a79fe97090178c183))
(declare-fun Tm_refine_03f62645e17425892a530d7cbbcf9e14 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03f62645e17425892a530d7cbbcf9e14))
  :named refinement_kinding_Tm_refine_03f62645e17425892a530d7cbbcf9e14))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
             ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
              (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x4)))
            ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
            (and
             ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
             (Valid
              ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
              (PulseCore.BaseHeapSig.disjoint_mem @u2 @x4 @x3))
             ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
             (=
              (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x4)
              (PulseCore.BaseHeapSig.join_mem @u2 @x4 @x3))))
           :qid refinement_interpretation_Tm_refine_03f62645e17425892a530d7cbbcf9e14.2)))
        :qid refinement_interpretation_Tm_refine_03f62645e17425892a530d7cbbcf9e14.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u2)))
    :qid refinement_interpretation_Tm_refine_03f62645e17425892a530d7cbbcf9e14))
  :named refinement_interpretation_Tm_refine_03f62645e17425892a530d7cbbcf9e14))
; haseq for Tm_refine_03f62645e17425892a530d7cbbcf9e14
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_03f62645e17425892a530d7cbbcf9e14 @u0))))
    :qid haseqTm_refine_03f62645e17425892a530d7cbbcf9e14))
  :named haseqTm_refine_03f62645e17425892a530d7cbbcf9e14))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_d62f7adcd8840678b06edd19d6b4f4b2))
  :named @kick_partial_app_d62f7adcd8840678b06edd19d6b4f4b2))



; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.BaseHeapSig.mem @u0)
       (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u0 @x1)))
     ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u0))
         ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
          (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2)))
        ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
        (and
         ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
          (PulseCore.BaseHeapSig.disjoint_mem @u0 @x2 @x1))
         ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(37,84-37,116)
         (=
          (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2)
          (PulseCore.BaseHeapSig.join_mem @u0 @x2 @x1))))
       :qid l_quant_interp_e7bec533ea0a7a0113d01b957cba0811.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.BaseHeapSig.mem @u0)
        (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u0 @x1))))
    :qid l_quant_interp_e7bec533ea0a7a0113d01b957cba0811))
  :named l_quant_interp_e7bec533ea0a7a0113d01b957cba0811))

(declare-fun Tm_abs_5aa06b1ea5d914843365d9afc08d2738 (Universe) Term)
; typing_Tm_abs_5aa06b1ea5d914843365d9afc08d2738
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_5aa06b1ea5d914843365d9afc08d2738 @u0)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_5aa06b1ea5d914843365d9afc08d2738 @u0))
    :qid typing_Tm_abs_5aa06b1ea5d914843365d9afc08d2738))
  :named typing_Tm_abs_5aa06b1ea5d914843365d9afc08d2738))
; interpretation_Tm_abs_5aa06b1ea5d914843365d9afc08d2738
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_5aa06b1ea5d914843365d9afc08d2738 @u1) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.BaseHeapSig.mem @u1)
      (Tm_abs_504b21ee3c1593a3f3dd01b464180285 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5aa06b1ea5d914843365d9afc08d2738 @u1) @x0))
    :qid interpretation_Tm_abs_5aa06b1ea5d914843365d9afc08d2738))
  :named interpretation_Tm_abs_5aa06b1ea5d914843365d9afc08d2738))










(declare-fun Tm_refine_3dd4d53966b163135a9e371a2a0aec03 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3dd4d53966b163135a9e371a2a0aec03))
  :named refinement_kinding_Tm_refine_3dd4d53966b163135a9e371a2a0aec03))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
      (iff
       ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
        (ApplyTT
         (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x3 @x4))
         @x5))
       ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
        (ApplyTT
         (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x4 @x3))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3dd4d53966b163135a9e371a2a0aec03))
  :named refinement_interpretation_Tm_refine_3dd4d53966b163135a9e371a2a0aec03))
; haseq for Tm_refine_3dd4d53966b163135a9e371a2a0aec03
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3dd4d53966b163135a9e371a2a0aec03))
  :named haseqTm_refine_3dd4d53966b163135a9e371a2a0aec03))
; x: mem -> squash (interp (star p q) x <==> interp (star q p) x)
(declare-fun Tm_arrow_034e77da794e74ff059409448db19756 (Universe Term Term) Term)
; kinding_Tm_arrow_034e77da794e74ff059409448db19756
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_034e77da794e74ff059409448db19756 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_034e77da794e74ff059409448db19756 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_034e77da794e74ff059409448db19756))
  :named kinding_Tm_arrow_034e77da794e74ff059409448db19756))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_034e77da794e74ff059409448db19756 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_034e77da794e74ff059409448db19756 @u2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_034e77da794e74ff059409448db19756))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_034e77da794e74ff059409448db19756))
; interpretation_Tm_arrow_034e77da794e74ff059409448db19756
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_034e77da794e74ff059409448db19756 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_3dd4d53966b163135a9e371a2a0aec03 @u1 @x2 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_034e77da794e74ff059409448db19756.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_034e77da794e74ff059409448db19756 @u1 @x2 @x3)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_034e77da794e74ff059409448db19756))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_034e77da794e74ff059409448db19756))


(declare-fun Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))
  :named refinement_kinding_Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
         (iff
          ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
           (ApplyTT
            (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x3 @x4))
            @x5))
          ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
           (ApplyTT
            (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x4 @x3))
            @x5))))
        :qid refinement_interpretation_Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))
  :named refinement_interpretation_Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))
; haseq for Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc @u0 @x1 @x2))))
    :qid haseqTm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))
  :named haseqTm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc))





; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop) (q: PulseCore.BaseHeapSig.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.BaseHeapSig.star p q == PulseCore.BaseHeapSig.star q p ==> p pure_result) ==>
;     (forall (c: PulseCore.BaseHeapSig.mem).
;         (* - Could not prove post-condition *)
;         forall (pure_result: Prims.unit).
;           (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) c <==>
;             (exists (m0: PulseCore.BaseHeapSig.mem)
;                 (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                 PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                 c == PulseCore.BaseHeapSig.join_mem m0 m1 /\ PulseCore.BaseHeapSig.interp p m0 /\
;                 PulseCore.BaseHeapSig.interp q m1)) ==>
;           (forall (pure_result: Prims.unit).
;               (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) c <==>
;                 (exists (m0: PulseCore.BaseHeapSig.mem)
;                     (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                     PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                     c == PulseCore.BaseHeapSig.join_mem m0 m1 /\ PulseCore.BaseHeapSig.interp q m0 /\
;                     PulseCore.BaseHeapSig.interp p m1)) ==>
;               (forall (a: PulseCore.BaseHeapSig.mem).
;                   (* - Could not prove post-condition *)
;                   forall (b: PulseCore.BaseHeapSig.mem).
;                     (* - Could not prove post-condition *)
;                     forall (pure_result: Prims.unit).
;                       (PulseCore.Heap2.disjoint a b <==> PulseCore.Heap2.disjoint b a) ==>
;                       (PulseCore.BaseHeapSig.disjoint_mem a b <==>
;                         PulseCore.BaseHeapSig.disjoint_mem b a)) /\
;               (forall (any_result:
;                   (x: PulseCore.BaseHeapSig.mem
;                       -> Prims.squash (forall (b: PulseCore.BaseHeapSig.mem).
;                               PulseCore.BaseHeapSig.disjoint_mem x b <==>
;                               PulseCore.BaseHeapSig.disjoint_mem b x)))
;                   (any_result:
;                   Prims.squash (forall (x: PulseCore.BaseHeapSig.mem)
;                         (b: PulseCore.BaseHeapSig.mem).
;                         PulseCore.BaseHeapSig.disjoint_mem x b <==>
;                         PulseCore.BaseHeapSig.disjoint_mem b x))
;                   (any_result:
;                   Prims.squash (forall (x: PulseCore.BaseHeapSig.mem)
;                         (b: PulseCore.BaseHeapSig.mem).
;                         PulseCore.BaseHeapSig.disjoint_mem x b <==>
;                         PulseCore.BaseHeapSig.disjoint_mem b x)).
;                   (forall (h0: PulseCore.BaseHeapSig.mem).
;                       (* - Could not prove post-condition *)
;                       forall (h1: PulseCore.BaseHeapSig.mem).
;                         (* - Could not prove post-condition *)
;                         PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                         PulseCore.BaseHeapSig.disjoint_mem h1 h0 ==>
;                         PulseCore.BaseHeapSig.disjoint_mem h0 h1 /\
;                         (forall (any_result: PulseCore.BaseHeapSig.mem).
;                             h1 == any_result ==>
;                             (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                 PulseCore.BaseHeapSig.join_mem h0 h1 == any_result ==>
;                                 PulseCore.BaseHeapSig.disjoint_mem h1 h0))) /\
;                   (forall (any_result: (_: PulseCore.BaseHeapSig.mem -> Prims.prop)).
;                       (fun h0 ->
;                           forall (h1: PulseCore.BaseHeapSig.mem).
;                             PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                             PulseCore.BaseHeapSig.disjoint_mem h1 h0 /\
;                             PulseCore.BaseHeapSig.join_mem h0 h1 ==
;                             PulseCore.BaseHeapSig.join_mem h1 h0) ==
;                       any_result ==>
;                       (forall (h0: PulseCore.BaseHeapSig.mem).
;                           (* - Could not prove post-condition *)
;                           (forall (h1: PulseCore.BaseHeapSig.mem).
;                               (* - Could not prove post-condition *)
;                               PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                               PulseCore.BaseHeapSig.disjoint_mem h1 h0 ==>
;                               PulseCore.BaseHeapSig.disjoint_mem h0 h1 /\
;                               (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                   h1 == any_result ==>
;                                   (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                       PulseCore.BaseHeapSig.join_mem h0 h1 == any_result ==>
;                                       PulseCore.BaseHeapSig.disjoint_mem h1 h0))) /\
;                           (forall (any_result: (_: PulseCore.BaseHeapSig.mem -> Prims.prop)).
;                               (fun h1 ->
;                                   PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                                   PulseCore.BaseHeapSig.disjoint_mem h1 h0 /\
;                                   PulseCore.BaseHeapSig.join_mem h0 h1 ==
;                                   PulseCore.BaseHeapSig.join_mem h1 h0) ==
;                               any_result ==>
;                               (forall (h1: PulseCore.BaseHeapSig.mem).
;                                   (* - Could not prove post-condition *)
;                                   (PulseCore.BaseHeapSig.disjoint_mem h0 h1 ==>
;                                     PulseCore.BaseHeapSig.disjoint_mem h1 h0 ==>
;                                     PulseCore.BaseHeapSig.disjoint_mem h0 h1 /\
;                                     (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                         h1 == any_result ==>
;                                         (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                             PulseCore.BaseHeapSig.join_mem h0 h1 == any_result ==>
;                                             PulseCore.BaseHeapSig.disjoint_mem h1 h0))) /\
;                                   (forall (_:
;                                       Prims.squash (PulseCore.BaseHeapSig.disjoint_mem h0 h1)).
;                                       (* - Could not prove post-condition *)
;                                       PulseCore.BaseHeapSig.disjoint_mem h1 h0 ==>
;                                       PulseCore.BaseHeapSig.disjoint_mem h0 h1 /\
;                                       (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                           h1 == any_result ==>
;                                           (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                               PulseCore.BaseHeapSig.join_mem h0 h1 == any_result ==>
;                                               PulseCore.BaseHeapSig.disjoint_mem h1 h0))) /\
;                                   (forall (any_result:
;                                       (_: Prims.squash (PulseCore.BaseHeapSig.disjoint_mem h0 h1)
;                                           -> Prims.prop)).
;                                       (fun _ ->
;                                           PulseCore.BaseHeapSig.disjoint_mem h1 h0 /\
;                                           PulseCore.BaseHeapSig.join_mem h0 h1 ==
;                                           PulseCore.BaseHeapSig.join_mem h1 h0) ==
;                                       any_result ==>
;                                       (forall (_:
;                                           Prims.squash (PulseCore.BaseHeapSig.disjoint_mem h0 h1)).
;                                           (* - Could not prove post-condition *)
;                                           PulseCore.Heap2.disjoint h0 h1 /\
;                                           (forall (pure_result: Prims.unit).
;                                               PulseCore.Heap2.disjoint h1 h0 /\
;                                               PulseCore.Heap2.join h0 h1 ==
;                                               PulseCore.Heap2.join h1 h0 ==>
;                                               PulseCore.BaseHeapSig.disjoint_mem h1 h0 /\
;                                               PulseCore.BaseHeapSig.join_mem h0 h1 ==
;                                               PulseCore.BaseHeapSig.join_mem h1 h0)))))) /\
;                       (forall (any_result:
;                           (x: PulseCore.BaseHeapSig.mem
;                               -> Prims.squash (forall (h1: PulseCore.BaseHeapSig.mem).
;                                       PulseCore.BaseHeapSig.disjoint_mem x h1 ==>
;                                       PulseCore.BaseHeapSig.disjoint_mem h1 x /\
;                                       PulseCore.BaseHeapSig.join_mem x h1 ==
;                                       PulseCore.BaseHeapSig.join_mem h1 x)))
;                           (any_result:
;                           Prims.squash (forall (x: PulseCore.BaseHeapSig.mem)
;                                 (h1: PulseCore.BaseHeapSig.mem).
;                                 PulseCore.BaseHeapSig.disjoint_mem x h1 ==>
;                                 PulseCore.BaseHeapSig.disjoint_mem h1 x /\
;                                 PulseCore.BaseHeapSig.join_mem x h1 ==
;                                 PulseCore.BaseHeapSig.join_mem h1 x)).
;                           (forall (x: PulseCore.BaseHeapSig.mem) (h1: PulseCore.BaseHeapSig.mem).
;                               PulseCore.BaseHeapSig.disjoint_mem x h1 ==>
;                               PulseCore.BaseHeapSig.disjoint_mem h1 x /\
;                               PulseCore.BaseHeapSig.join_mem x h1 ==
;                               PulseCore.BaseHeapSig.join_mem h1 x) ==>
;                           (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) c <==>
;                             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) c)))))) /\
;     (forall (any_result:
;         (x: PulseCore.BaseHeapSig.mem
;             -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) x <==>
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) x)))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) x <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) x))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) x <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) x))
;         (pure_result: Prims.unit).
;         ((forall (c: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p q) c <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q p) c) ==>
;           PulseCore.BaseHeapSig.star p q == PulseCore.BaseHeapSig.star q p) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_commutative’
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
      (and
       (HasType @x0 (PulseCore.BaseHeapSig.slprop uu___50))
       (HasType @x1 (PulseCore.BaseHeapSig.slprop uu___50)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(32,47-32,69); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(32,47-32,69); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
               (=
                (PulseCore.BaseHeapSig.star uu___50 @x0 @x1)
                (PulseCore.BaseHeapSig.star uu___50 @x1 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(33,2-40,45); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (PulseCore.BaseHeapSig.mem uu___50))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                 (iff
                  ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___50)
                     (PulseCore.BaseHeapSig.star uu___50 @x0 @x1))
                    @x3))
                  ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                  (exists ((@x5 Term) (@x6 Term))
                   (! (and
                     (HasType @x5 (PulseCore.BaseHeapSig.mem uu___50))
                     (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___50 @x5))
                     ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                      (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x5 @x6))
                     ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                     (= @x3 (PulseCore.BaseHeapSig.join_mem uu___50 @x5 @x6))
                     ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                      (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___50) @x0) @x5))
                     ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(34,4-34,14)
                      (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___50) @x1) @x6)))
                    :qid @query.5))))
                ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.unit)
                    ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                    (iff
                     ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                      (ApplyTT
                       (ApplyTT
                        (PulseCore.BaseHeapSig.interp@tok uu___50)
                        (PulseCore.BaseHeapSig.star uu___50 @x1 @x0))
                       @x3))
                     ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                     (exists ((@x6 Term) (@x7 Term))
                      (! (and
                        (HasType @x6 (PulseCore.BaseHeapSig.mem uu___50))
                        (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___50 @x6))
                        ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                         (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x6 @x7))
                        ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                        (= @x3 (PulseCore.BaseHeapSig.join_mem uu___50 @x6 @x7))
                        ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___50) @x1) @x6))
                        ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(35,4-35,14)
                         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___50) @x0) @x7)))
                       :qid @query.7))))
                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                   (and
                    ;; def=PulseCore.BaseHeapSig.fst(33,72-39,3); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 (PulseCore.BaseHeapSig.mem uu___50))
                       ;; def=PulseCore.BaseHeapSig.fst(36,4-36,100); use=PulseCore.BaseHeapSig.fst(36,4-36,100)
                       (forall ((@x7 Term))
                        (! (implies
                          (HasType @x7 (PulseCore.BaseHeapSig.mem uu___50))
                          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 Prims.unit)
                              ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                              (iff
                               ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                                (PulseCore.Heap2.disjoint uu___50 @x6 @x7))
                               ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.BaseHeapSig.fst(36,84-36,96)
                                (PulseCore.Heap2.disjoint uu___50 @x7 @x6))))
                             ;; def=PulseCore.BaseHeapSig.fst(36,37-36,75); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                             (or
                              label_3
                              ;; def=PulseCore.BaseHeapSig.fst(36,37-36,75); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                              (iff
                               ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                               (Valid
                                ;; def=PulseCore.BaseHeapSig.fst(36,37-36,53); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                                (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x6 @x7))
                               ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                               (Valid
                                ;; def=PulseCore.BaseHeapSig.fst(36,59-36,75); use=PulseCore.BaseHeapSig.fst(36,81-36,100)
                                (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x7 @x6)))))
                            :qid @query.10)))
                         :qid @query.9)))
                      :qid @query.8))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 (Tm_arrow_9ef01e8b668f856c7da3f77c887fe888 uu___50))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                       (forall ((@x7 Term))
                        (! (implies
                          (HasType @x7 (Tm_refine_5403c27fca5d734410590e29156562c5 uu___50))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                          (forall ((@x8 Term))
                           (! (implies
                             (HasType @x8 (Tm_refine_5403c27fca5d734410590e29156562c5 uu___50))
                             ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                             (and
                              ;; def=PulseCore.BaseHeapSig.fst(33,72-39,3); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                              (forall ((@x9 Term))
                               (! (implies
                                 (HasType @x9 (PulseCore.BaseHeapSig.mem uu___50))
                                 ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 (PulseCore.BaseHeapSig.mem uu___50))
                                     ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
                                     (Valid
                                      ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
                                      (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x9 @x10))
                                     ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
                                     (Valid
                                      ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
                                      (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x10 @x9)))
                                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                    (and
                                     ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                     (or
                                      label_4
                                      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                      (Valid
                                       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                       (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x9 @x10)))
                                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 (PulseCore.BaseHeapSig.mem uu___50))
                                         ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                         (= @x10 @x11))
                                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType @x12 (PulseCore.BaseHeapSig.mem uu___50))
                                            ;; def=Prims.fst(160,41-160,42); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                            (=
                                             (PulseCore.BaseHeapSig.join_mem uu___50 @x9 @x10)
                                             @x12))
                                           ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                           (or
                                            label_5
                                            ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                            (Valid
                                             ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                             (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x10 @x9))))
                                          :qid @query.17)))
                                       :qid @query.16))))
                                   :qid @query.15)))
                                :qid @query.14))
                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 (Tm_arrow_d7596da2852b346f595f5c8f942306cb uu___50))
                                  ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                                  (= (Tm_abs_5aa06b1ea5d914843365d9afc08d2738 uu___50) @x9))
                                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                                 (and
                                  ;; def=PulseCore.BaseHeapSig.fst(33,72-39,3); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (HasType @x10 (PulseCore.BaseHeapSig.mem uu___50))
                                     ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                     (and
                                      ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x11 (PulseCore.BaseHeapSig.mem uu___50))
                                          ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
                                          (Valid
                                           ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,39-37,57)
                                           (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x10 @x11))
                                          ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
                                          (Valid
                                           ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,62-37,80)
                                           (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x11 @x10)))
                                         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                         (and
                                          ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                          (or
                                           label_6
                                           ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                           (Valid
                                            ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                            (PulseCore.BaseHeapSig.disjoint_mem uu___50 @x10 @x11)))
                                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                          (forall ((@x12 Term))
                                           (! (implies
                                             (and
                                              (HasType @x12 (PulseCore.BaseHeapSig.mem uu___50))
                                              ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                              (= @x11 @x12))
                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x13 (PulseCore.BaseHeapSig.mem uu___50))
                                                 ;; def=Prims.fst(160,41-160,42); use=PulseCore.BaseHeapSig.fst(37,62-37,116)
                                                 (=
                                                  (PulseCore.BaseHeapSig.join_mem uu___50 @x10 @x11)
                                                  @x13))
                                                ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                                (or
                                                 label_7
                                                 ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                                 (Valid
                                                  ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                                  (PulseCore.BaseHeapSig.disjoint_mem
                                                   uu___50
                                                   @x11
                                                   @x10))))
                                               :qid @query.22)))
                                            :qid @query.21))))
                                        :qid @query.20))
                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x11
                                           (Tm_arrow_d7596da2852b346f595f5c8f942306cb uu___50))
                                          ;; def=FStar.Classical.Sugar.fsti(107,7-107,8); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                          (=
                                           (Tm_abs_504b21ee3c1593a3f3dd01b464180285 uu___50 @x10)
                                           @x11))
                                         ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (HasType @x12 (PulseCore.BaseHeapSig.mem uu___50))
                                            ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                            (and
                                             (implies
                                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                              (and
                                               ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                (PulseCore.BaseHeapSig.disjoint_mem
                                                 uu___50
                                                 @x10
                                                 @x12))
                                               ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                (PulseCore.BaseHeapSig.disjoint_mem
                                                 uu___50
                                                 @x12
                                                 @x10)))
                                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                              (and
                                               ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                               (or
                                                label_8
                                                ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                (Valid
                                                 ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                 (PulseCore.BaseHeapSig.disjoint_mem
                                                  uu___50
                                                  @x10
                                                  @x12)))
                                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x13 (PulseCore.BaseHeapSig.mem uu___50))
                                                   ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                   (= @x12 @x13))
                                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x14
                                                       (PulseCore.BaseHeapSig.mem uu___50))
                                                      ;; def=Prims.fst(160,41-160,42); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                      (=
                                                       (PulseCore.BaseHeapSig.join_mem
                                                        uu___50
                                                        @x10
                                                        @x12)
                                                       @x14))
                                                     ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                                     (or
                                                      label_9
                                                      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                      (Valid
                                                       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                       (PulseCore.BaseHeapSig.disjoint_mem
                                                        uu___50
                                                        @x12
                                                        @x10))))
                                                    :qid @query.26)))
                                                 :qid @query.25))))
                                             ;; def=PulseCore.BaseHeapSig.fst(38,6-38,57); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x13
                                                  (Prims.squash
                                                   (PulseCore.BaseHeapSig.disjoint_mem
                                                    uu___50
                                                    @x10
                                                    @x12)))
                                                 ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                 (Valid
                                                  ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                  (PulseCore.BaseHeapSig.disjoint_mem
                                                   uu___50
                                                   @x12
                                                   @x10)))
                                                ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                (and
                                                 ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,96-37,98)
                                                 (or
                                                  label_10
                                                  ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                  (Valid
                                                   ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                   (PulseCore.BaseHeapSig.disjoint_mem
                                                    uu___50
                                                    @x10
                                                    @x12)))
                                                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x14
                                                      (PulseCore.BaseHeapSig.mem uu___50))
                                                     ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                     (= @x12 @x14))
                                                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                    (forall ((@x15 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x15
                                                         (PulseCore.BaseHeapSig.mem uu___50))
                                                        ;; def=Prims.fst(160,41-160,42); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                        (=
                                                         (PulseCore.BaseHeapSig.join_mem
                                                          uu___50
                                                          @x10
                                                          @x12)
                                                         @x15))
                                                       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(37,114-37,116)
                                                       (or
                                                        label_11
                                                        ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                        (Valid
                                                         ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                         (PulseCore.BaseHeapSig.disjoint_mem
                                                          uu___50
                                                          @x12
                                                          @x10))))
                                                      :qid @query.29)))
                                                   :qid @query.28))))
                                               :qid @query.27))
                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x13
                                                  (Tm_arrow_04286952f88e2496bae3cb85c294f449
                                                   uu___50
                                                   @x10
                                                   @x12))
                                                 ;; def=FStar.Classical.Sugar.fsti(124,9-124,10); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                 (=
                                                  (Tm_abs_c85f70b488713883dd7944676db197c8
                                                   uu___50
                                                   @x10
                                                   @x12)
                                                  @x13))
                                                ;; def=PulseCore.BaseHeapSig.fst(38,6-38,57); use=PulseCore.BaseHeapSig.fst(38,6-38,57)
                                                (forall ((@x14 Term))
                                                 (! (implies
                                                   (HasType
                                                    @x14
                                                    (Prims.squash
                                                     (PulseCore.BaseHeapSig.disjoint_mem
                                                      uu___50
                                                      @x10
                                                      @x12)))
                                                   ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                   (and
                                                    ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                    (or
                                                     label_12
                                                     ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                     (Valid
                                                      ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                      (PulseCore.Heap2.disjoint uu___50 @x10 @x12)))
                                                    ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                    (forall ((@x15 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x15 Prims.unit)
                                                        ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                        (Valid
                                                         ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                         (PulseCore.Heap2.disjoint uu___50 @x12 @x10))
                                                        ;; def=PulseCore.Heap2.fsti(92,7-92,31); use=PulseCore.BaseHeapSig.fst(38,35-38,51)
                                                        (=
                                                         (PulseCore.Heap2.join uu___50 @x10 @x12)
                                                         (PulseCore.Heap2.join uu___50 @x12 @x10)))
                                                       ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                       (and
                                                        ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                        (or
                                                         label_13
                                                         ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                         (Valid
                                                          ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                          (PulseCore.BaseHeapSig.disjoint_mem
                                                           uu___50
                                                           @x12
                                                           @x10)))
                                                        ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                        (or
                                                         label_14
                                                         ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(38,32-38,57)
                                                         (=
                                                          (PulseCore.BaseHeapSig.join_mem
                                                           uu___50
                                                           @x10
                                                           @x12)
                                                          (PulseCore.BaseHeapSig.join_mem
                                                           uu___50
                                                           @x12
                                                           @x10)))))
                                                      :qid @query.32))))
                                                  :qid @query.31)))
                                               :qid @query.30))))
                                           :qid @query.24)))
                                        :qid @query.23))))
                                    :qid @query.19))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (HasType
                                      @x10
                                      (Tm_arrow_30d61967f205007a79fe97090178c183 uu___50))
                                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,72-39,3)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x11
                                          (Tm_refine_03f62645e17425892a530d7cbbcf9e14 uu___50))
                                         ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (HasType @x12 (PulseCore.BaseHeapSig.mem uu___50))
                                            ;; def=PulseCore.BaseHeapSig.fst(37,4-38,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 (PulseCore.BaseHeapSig.mem uu___50))
                                                ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                                (Valid
                                                 ;; def=PulseCore.BaseHeapSig.fst(37,39-37,57); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                                 (PulseCore.BaseHeapSig.disjoint_mem
                                                  uu___50
                                                  @x12
                                                  @x13)))
                                               ;; def=PulseCore.BaseHeapSig.fst(37,62-37,116); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                               (and
                                                ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                                (Valid
                                                 ;; def=PulseCore.BaseHeapSig.fst(37,62-37,80); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                                 (PulseCore.BaseHeapSig.disjoint_mem
                                                  uu___50
                                                  @x13
                                                  @x12))
                                                ;; def=PulseCore.BaseHeapSig.fst(37,84-37,116); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                                (=
                                                 (PulseCore.BaseHeapSig.join_mem uu___50 @x12 @x13)
                                                 (PulseCore.BaseHeapSig.join_mem uu___50 @x13 @x12))))
                                              :qid @query.36)))
                                           :qid @query.35)))
                                        ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                        (or
                                         label_15
                                         ;; def=PulseCore.BaseHeapSig.fst(33,22-33,66); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                         (iff
                                          ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                          (Valid
                                           ;; def=PulseCore.BaseHeapSig.fst(33,22-33,41); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                           (ApplyTT
                                            (ApplyTT
                                             (PulseCore.BaseHeapSig.interp@tok uu___50)
                                             (PulseCore.BaseHeapSig.star uu___50 @x0 @x1))
                                            @x3))
                                          ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                          (Valid
                                           ;; def=PulseCore.BaseHeapSig.fst(33,47-33,66); use=PulseCore.BaseHeapSig.fst(37,4-38,57)
                                           (ApplyTT
                                            (ApplyTT
                                             (PulseCore.BaseHeapSig.interp@tok uu___50)
                                             (PulseCore.BaseHeapSig.star uu___50 @x1 @x0))
                                            @x3)))))
                                       :qid @query.34)))
                                    :qid @query.33))))
                                :qid @query.18))))
                            :qid @query.13)))
                         :qid @query.12)))
                      :qid @query.11))))
                  :qid @query.6)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_arrow_034e77da794e74ff059409448db19756 uu___50 @x0 @x1))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc uu___50 @x0 @x1))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(33,2-40,45)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 (Tm_refine_1375fe4ae6e4e2ac09656ba55b4e3abc uu___50 @x0 @x1))
                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.unit)
                       ;; def=PulseCore.BaseHeapSig.fsti(63,8-63,59); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                       (implies
                        ;; def=PulseCore.BaseHeapSig.fsti(63,9-63,47); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                        (forall ((@x7 Term))
                         (! (implies
                           (HasType @x7 (PulseCore.BaseHeapSig.mem uu___50))
                           ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,46); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                           (iff
                            ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___50)
                               (PulseCore.BaseHeapSig.star uu___50 @x0 @x1))
                              @x7))
                            ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___50)
                               (PulseCore.BaseHeapSig.star uu___50 @x1 @x0))
                              @x7))))
                          :qid @query.41))
                        ;; def=PulseCore.BaseHeapSig.fsti(63,52-63,58); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                        (=
                         (PulseCore.BaseHeapSig.star uu___50 @x0 @x1)
                         (PulseCore.BaseHeapSig.star uu___50 @x1 @x0))))
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(40,2-40,23)
                       (ApplyTT @x2 @x6)))
                     :qid @query.40)))
                  :qid @query.39)))
               :qid @query.38)))
            :qid @query.37))))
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

; QUERY ID: (PulseCore.BaseHeapSig.star_commutative, 1)
; STATUS: unsat
