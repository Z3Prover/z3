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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
(declare-fun PulseCore.Heap.heap (Universe) Term)
; Constructor
(declare-fun PulseCore.Heap2.Mkheap (Universe Term Term) Term)
; Projector
(declare-fun PulseCore.Heap2.Mkheap_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Heap2.Mkheap_@concrete (Term) Term)
; Projector
(declare-fun PulseCore.Heap2.Mkheap_@ghost (Term) Term)
(declare-fun PulseCore.Heap2.__proj__Mkheap__item__concrete (Universe Term) Term)
(declare-fun PulseCore.Heap2.__proj__Mkheap__item__ghost (Universe Term) Term)
(declare-fun PulseCore.Heap2.concrete (Universe Term) Term)
; Constructor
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
; Discriminator definition
(define-fun is-PulseCore.Heap2.Mkheap ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (PulseCore.Heap2.Mkheap
    (PulseCore.Heap2.Mkheap_@0 __@x0)
    (PulseCore.Heap2.Mkheap_@concrete __@x0)
    (PulseCore.Heap2.Mkheap_@ghost __@x0)))))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 110 (Term_constr_id (PulseCore.Heap2.Mkheap @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap2.Mkheap @u0 @x1 @x2))
    :qid constructor_distinct_PulseCore.Heap2.Mkheap))
  :named constructor_distinct_PulseCore.Heap2.Mkheap))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe))
   (! (= 104 (Term_constr_id (PulseCore.Heap2.heap @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid constructor_distinct_PulseCore.Heap2.heap))
  :named constructor_distinct_PulseCore.Heap2.heap))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1))
     (and
      (HasTypeFuel @u0 @x2 (PulseCore.Heap.heap @u1))
      (HasTypeFuel @u0 @x3 (FStar.Ghost.erased (U_succ @u1) (PulseCore.Heap.heap @u1)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1)))
    :qid data_elim_PulseCore.Heap2.Mkheap))
  :named data_elim_PulseCore.Heap2.Mkheap))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (PulseCore.Heap.heap @u1))
      (HasTypeFuel @u0 @x3 (FStar.Ghost.erased (U_succ @u1) (PulseCore.Heap.heap @u1))))
     (HasTypeFuel @u0 (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1)))
    :pattern ((HasTypeFuel @u0 (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1)))
    :qid data_typing_intro_PulseCore.Heap2.Mkheap@tok))
  :named data_typing_intro_PulseCore.Heap2.Mkheap@tok))
; Equation for PulseCore.Heap2.concrete
;;; Fact-ids: Name PulseCore.Heap2.concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(13,4-13,12); use=PulseCore.Heap2.fst(13,4-13,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.concrete @u0 @x1) (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1))
    :pattern ((PulseCore.Heap2.concrete @u0 @x1))
    :qid equation_PulseCore.Heap2.concrete))
  :named equation_PulseCore.Heap2.concrete))
; inversion axiom
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
     (and (is-PulseCore.Heap2.Mkheap @x1) (= @u2 (PulseCore.Heap2.Mkheap_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2)))
    :qid fuel_guarded_inversion_PulseCore.Heap2.heap))
  :named fuel_guarded_inversion_PulseCore.Heap2.heap))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid function_token_typing_PulseCore.Heap.heap))
  :named function_token_typing_PulseCore.Heap.heap))
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid kinding_PulseCore.Heap2.heap@tok))
  :named kinding_PulseCore.Heap2.heap@tok))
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
; Projector equation
;;; Fact-ids: Name PulseCore.Heap2.__proj__Mkheap__item__concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(10,2-10,10); use=PulseCore.Heap2.fst(10,2-10,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1)
     (PulseCore.Heap2.Mkheap_@concrete @x1))
    :pattern ((PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1))
    :qid proj_equation_PulseCore.Heap2.Mkheap_@concrete))
  :named proj_equation_PulseCore.Heap2.Mkheap_@concrete))
; Projector equation
;;; Fact-ids: Name PulseCore.Heap2.__proj__Mkheap__item__ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(11,2-11,7); use=PulseCore.Heap2.fst(11,2-11,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1) (PulseCore.Heap2.Mkheap_@ghost @x1))
    :pattern ((PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
    :qid proj_equation_PulseCore.Heap2.Mkheap_@ghost))
  :named proj_equation_PulseCore.Heap2.Mkheap_@ghost))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.Mkheap_@0 (PulseCore.Heap2.Mkheap @u0 @x1 @x2)) @u0)
    :pattern ((PulseCore.Heap2.Mkheap @u0 @x1 @x2))
    :qid projection_inverse_PulseCore.Heap2.Mkheap_@0))
  :named projection_inverse_PulseCore.Heap2.Mkheap_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.Mkheap_@concrete (PulseCore.Heap2.Mkheap @u0 @x1 @x2)) @x1)
    :pattern ((PulseCore.Heap2.Mkheap @u0 @x1 @x2))
    :qid projection_inverse_PulseCore.Heap2.Mkheap_@concrete))
  :named projection_inverse_PulseCore.Heap2.Mkheap_@concrete))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.Mkheap_@ghost (PulseCore.Heap2.Mkheap @u0 @x1 @x2)) @x2)
    :pattern ((PulseCore.Heap2.Mkheap @u0 @x1 @x2))
    :qid projection_inverse_PulseCore.Heap2.Mkheap_@ghost))
  :named projection_inverse_PulseCore.Heap2.Mkheap_@ghost))
; subterm ordering
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.Heap2.Mkheap @u1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.Heap2.Mkheap @u1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap2.Mkheap @u1 @x2 @x3) (PulseCore.Heap2.heap @u1)))
    :qid subterm_ordering_PulseCore.Heap2.Mkheap))
  :named subterm_ordering_PulseCore.Heap2.Mkheap))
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
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid typing_PulseCore.Heap.heap))
  :named typing_PulseCore.Heap.heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.__proj__Mkheap__item__concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(10,2-10,10); use=PulseCore.Heap2.fst(10,2-10,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1))
    :qid typing_PulseCore.Heap2.__proj__Mkheap__item__concrete))
  :named typing_PulseCore.Heap2.__proj__Mkheap__item__concrete))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.__proj__Mkheap__item__ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(11,2-11,7); use=PulseCore.Heap2.fst(11,2-11,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType
      (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1)
      (FStar.Ghost.erased (U_succ @u0) (PulseCore.Heap.heap @u0))))
    :pattern ((PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
    :qid typing_PulseCore.Heap2.__proj__Mkheap__item__ghost))
  :named typing_PulseCore.Heap2.__proj__Mkheap__item__ghost))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(13,4-13,12); use=PulseCore.Heap2.fst(13,4-13,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.Heap2.concrete @u0 @x1) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap2.concrete @u0 @x1))
    :qid typing_PulseCore.Heap2.concrete))
  :named typing_PulseCore.Heap2.concrete))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8baa262686831fed6a58a0a0c177b00c (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(15,29-15,76); use=PulseCore.Heap2.fst(15,29-15,76)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named refinement_kinding_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(15,29-15,76); use=PulseCore.Heap2.fst(15,29-15,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ @u2) (PulseCore.Heap2.heap @u2)))
      ;; def=PulseCore.Heap2.fst(15,47-15,73); use=PulseCore.Heap2.fst(15,47-15,73)
      (=
       (PulseCore.Heap2.concrete @u2 @x3)
       (PulseCore.Heap2.concrete
        @u2
        (FStar.Ghost.reveal (U_succ @u2) (PulseCore.Heap2.heap @u2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named refinement_interpretation_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
; haseq for Tm_refine_8baa262686831fed6a58a0a0c177b00c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(15,29-15,76); use=PulseCore.Heap2.fst(15,29-15,76)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (FStar.Ghost.erased (U_succ @u0) (PulseCore.Heap2.heap @u0)))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1))))
    :qid haseqTm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named haseqTm_refine_8baa262686831fed6a58a0a0c177b00c))
; Encoding query formula : forall (h0: PulseCore.Heap2.heap)
;   (h1:
;   FStar.Ghost.erased PulseCore.Heap2.heap
;     {PulseCore.Heap2.concrete h0 == PulseCore.Heap2.concrete h1}).
;   (* - Could not prove post-condition *) PulseCore.Heap2.Mkheap h0.concrete h1.ghost == h1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let upd_ghost_heap’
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
       (HasType @x0 (PulseCore.Heap2.heap uu___66))
       (HasType @x1 (Tm_refine_8baa262686831fed6a58a0a0c177b00c uu___66 @x0)))
      ;; def=PulseCore.Heap2.fst(16,14-16,29); use=PulseCore.Heap2.fst(17,6-17,30)
      (or
       label_1
       ;; def=PulseCore.Heap2.fst(16,14-16,29); use=PulseCore.Heap2.fst(17,6-17,30)
       (=
        (PulseCore.Heap2.Mkheap
         uu___66
         (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost
          uu___66
          (FStar.Ghost.reveal (U_succ uu___66) (PulseCore.Heap2.heap uu___66) @x1)))
        (FStar.Ghost.reveal (U_succ uu___66) (PulseCore.Heap2.heap uu___66) @x1))))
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

; QUERY ID: (PulseCore.Heap2.upd_ghost_heap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Tags.CONCRETE () Term)
; data constructor proxy: PulseCore.Tags.CONCRETE
(declare-fun PulseCore.Tags.CONCRETE@tok () Term)
; Constructor
(declare-fun PulseCore.Tags.GHOST () Term)
; data constructor proxy: PulseCore.Tags.GHOST
(declare-fun PulseCore.Tags.GHOST@tok () Term)
; Constructor
(declare-fun PulseCore.Tags.tag () Term)
(declare-fun PulseCore.Tags.uu___is_CONCRETE (Term) Term)
(declare-fun PulseCore.Tags.uu___is_GHOST (Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-PulseCore.Tags.CONCRETE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Tags.CONCRETE)))
; Discriminator definition
(define-fun is-PulseCore.Tags.GHOST ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Tags.GHOST)))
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
; Assumption: PulseCore.Tags.tag__uu___haseq
;;; Fact-ids: Name PulseCore.Tags.tag__uu___haseq; Namespace PulseCore.Tags
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Tags.tag)) :named assumption_PulseCore.Tags.tag__uu___haseq))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= 109 (Term_constr_id PulseCore.Tags.CONCRETE))
  :named constructor_distinct_PulseCore.Tags.CONCRETE))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= 107 (Term_constr_id PulseCore.Tags.GHOST)) :named constructor_distinct_PulseCore.Tags.GHOST))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= 101 (Term_constr_id PulseCore.Tags.tag)) :named constructor_distinct_PulseCore.Tags.tag))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(5,4-5,12); use=PulseCore.Tags.fst(5,4-5,12)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Tags.CONCRETE PulseCore.Tags.tag)
    :pattern ((HasTypeFuel @u0 PulseCore.Tags.CONCRETE PulseCore.Tags.tag))
    :qid data_typing_intro_PulseCore.Tags.CONCRETE@tok))
  :named data_typing_intro_PulseCore.Tags.CONCRETE@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(4,4-4,9); use=PulseCore.Tags.fst(4,4-4,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Tags.GHOST PulseCore.Tags.tag)
    :pattern ((HasTypeFuel @u0 PulseCore.Tags.GHOST PulseCore.Tags.tag))
    :qid data_typing_intro_PulseCore.Tags.GHOST@tok))
  :named data_typing_intro_PulseCore.Tags.GHOST@tok))
; Discriminator equation
;;; Fact-ids: Name PulseCore.Tags.uu___is_CONCRETE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(5,4-5,12); use=PulseCore.Tags.fst(5,4-5,12)
  (forall ((@x0 Term))
   (! (= (PulseCore.Tags.uu___is_CONCRETE @x0) (BoxBool (is-PulseCore.Tags.CONCRETE @x0)))
    :pattern ((PulseCore.Tags.uu___is_CONCRETE @x0))
    :qid disc_equation_PulseCore.Tags.CONCRETE))
  :named disc_equation_PulseCore.Tags.CONCRETE))
; Discriminator equation
;;; Fact-ids: Name PulseCore.Tags.uu___is_GHOST; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(4,4-4,9); use=PulseCore.Tags.fst(4,4-4,9)
  (forall ((@x0 Term))
   (! (= (PulseCore.Tags.uu___is_GHOST @x0) (BoxBool (is-PulseCore.Tags.GHOST @x0)))
    :pattern ((PulseCore.Tags.uu___is_GHOST @x0))
    :qid disc_equation_PulseCore.Tags.GHOST))
  :named disc_equation_PulseCore.Tags.GHOST))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.CONCRETE@tok PulseCore.Tags.CONCRETE)
  :named equality_tok_PulseCore.Tags.CONCRETE@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.GHOST@tok PulseCore.Tags.GHOST) :named equality_tok_PulseCore.Tags.GHOST@tok))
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
; inversion axiom
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(3,5-3,8); use=PulseCore.Tags.fst(3,5-3,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Tags.tag)
     (or (is-PulseCore.Tags.GHOST @x1) (is-PulseCore.Tags.CONCRETE @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Tags.tag))
    :qid fuel_guarded_inversion_PulseCore.Tags.tag))
  :named fuel_guarded_inversion_PulseCore.Tags.tag))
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
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.tag (Tm_type U_zero)) :named kinding_PulseCore.Tags.tag@tok))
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
;;; Fact-ids: Name PulseCore.Tags.uu___is_CONCRETE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(5,4-5,12); use=PulseCore.Tags.fst(5,4-5,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Tags.tag)
     (HasType (PulseCore.Tags.uu___is_CONCRETE @x0) Prims.bool))
    :pattern ((PulseCore.Tags.uu___is_CONCRETE @x0))
    :qid typing_PulseCore.Tags.uu___is_CONCRETE))
  :named typing_PulseCore.Tags.uu___is_CONCRETE))
; free var typing
;;; Fact-ids: Name PulseCore.Tags.uu___is_GHOST; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(4,4-4,9); use=PulseCore.Tags.fst(4,4-4,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Tags.tag)
     (HasType (PulseCore.Tags.uu___is_GHOST @x0) Prims.bool))
    :pattern ((PulseCore.Tags.uu___is_GHOST @x0))
    :qid typing_PulseCore.Tags.uu___is_GHOST))
  :named typing_PulseCore.Tags.uu___is_GHOST))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.CONCRETE@tok PulseCore.Tags.tag)
  :named typing_tok_PulseCore.Tags.CONCRETE@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.GHOST@tok PulseCore.Tags.tag) :named typing_tok_PulseCore.Tags.GHOST@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: PulseCore.Tags.tag) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post PulseCore.Heap.heap).
;     (forall (x: PulseCore.Heap.heap). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(CONCRETE? t) /\ ~(GHOST? t) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let get’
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
      (and (HasType @x0 PulseCore.Tags.tag) (HasType @x1 (PulseCore.Heap2.heap a)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post (U_succ a) (PulseCore.Heap.heap a)))
          ;; def=Prims.fst(368,29-368,90); use=PulseCore.Heap2.fst(21,2-23,20)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fst(21,2-23,20)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fst(21,2-23,20)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=PulseCore.Heap2.fst(20,9-20,10); use=PulseCore.Heap2.fst(21,8-21,9)
          (not
           ;; def=PulseCore.Heap2.fst(20,9-20,10); use=PulseCore.Heap2.fst(21,8-21,9)
           (BoxBool_proj_0 (PulseCore.Tags.uu___is_CONCRETE @x0)))
          ;; def=PulseCore.Heap2.fst(20,9-20,10); use=PulseCore.Heap2.fst(21,8-21,9)
          (not
           ;; def=PulseCore.Heap2.fst(20,9-20,10); use=PulseCore.Heap2.fst(21,8-21,9)
           (BoxBool_proj_0 (PulseCore.Tags.uu___is_GHOST @x0))))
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

; QUERY ID: (PulseCore.Heap2.get, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: PulseCore.Tags.tag) (h': PulseCore.Heap.heap) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post PulseCore.Heap2.heap).
;     (forall (x: PulseCore.Heap2.heap). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(CONCRETE? t) /\ ~(GHOST? t) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let put’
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
       (HasType @x0 PulseCore.Tags.tag)
       (HasType @x1 (PulseCore.Heap.heap a))
       (HasType @x2 (PulseCore.Heap2.heap a)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post (U_succ a) (PulseCore.Heap2.heap a)))
          ;; def=Prims.fst(368,29-368,90); use=PulseCore.Heap2.fst(25,2-27,34)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fst(25,2-27,34)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fst(25,2-27,34)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2))
          ;; def=PulseCore.Heap2.fst(24,9-24,10); use=PulseCore.Heap2.fst(25,8-25,9)
          (not
           ;; def=PulseCore.Heap2.fst(24,9-24,10); use=PulseCore.Heap2.fst(25,8-25,9)
           (BoxBool_proj_0 (PulseCore.Tags.uu___is_CONCRETE @x0)))
          ;; def=PulseCore.Heap2.fst(24,9-24,10); use=PulseCore.Heap2.fst(25,8-25,9)
          (not
           ;; def=PulseCore.Heap2.fst(24,9-24,10); use=PulseCore.Heap2.fst(25,8-25,9)
           (BoxBool_proj_0 (PulseCore.Tags.uu___is_GHOST @x0))))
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

; QUERY ID: (PulseCore.Heap2.put, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.core_ref () Term)
(declare-fun PulseCore.Heap.core_ref_null (Dummy_sort) Term)
(declare-fun PulseCore.Heap2.core_ref () Term)
(declare-fun PulseCore.Heap2.core_ref_null (Dummy_sort) Term)
; Equation for PulseCore.Heap2.core_ref
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (= PulseCore.Heap2.core_ref PulseCore.Heap.core_ref) :named equation_PulseCore.Heap2.core_ref))
; Equation for PulseCore.Heap2.core_ref_null
;;; Fact-ids: Name PulseCore.Heap2.core_ref_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(31,4-31,17); use=PulseCore.Heap2.fst(31,4-31,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.Heap2.fst(31,4-31,17); use=PulseCore.Heap2.fst(31,4-31,17)
     (PulseCore.Heap2.core_ref_null @u0)
     (PulseCore.Heap.core_ref_null Dummy_value))
    :pattern
     (;; def=PulseCore.Heap2.fst(31,4-31,17); use=PulseCore.Heap2.fst(31,4-31,17)
      (PulseCore.Heap2.core_ref_null @u0))
    :qid equation_PulseCore.Heap2.core_ref_null))
  :named equation_PulseCore.Heap2.core_ref_null))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap.core_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap2.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.core_ref (Tm_type U_zero)) :named typing_PulseCore.Heap.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.core_ref_null; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(69,4-69,17); use=PulseCore.Heap.fsti(69,4-69,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Heap.core_ref_null @u0) PulseCore.Heap.core_ref)
    :pattern ((PulseCore.Heap.core_ref_null @u0))
    :qid typing_PulseCore.Heap.core_ref_null))
  :named typing_PulseCore.Heap.core_ref_null))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero)) :named typing_PulseCore.Heap2.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(31,4-31,17); use=PulseCore.Heap2.fst(31,4-31,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Heap2.core_ref_null @u0) PulseCore.Heap2.core_ref)
    :pattern ((PulseCore.Heap2.core_ref_null @u0))
    :qid typing_PulseCore.Heap2.core_ref_null))
  :named typing_PulseCore.Heap2.core_ref_null))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (r: PulseCore.Heap.core_ref) (b: Prims.bool).
;   (b <==> r == PulseCore.Heap.core_ref_null) ==> (b <==> r == PulseCore.Heap2.core_ref_null)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let core_ref_is_null’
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
   ;; def=PulseCore.Heap2.fst(32,23-32,41); use=PulseCore.Heap2.fst(32,23-32,41)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.Heap.core_ref)
       (HasType @x1 Prims.bool)
       ;; def=PulseCore.Heap.fsti(77,45-77,70); use=PulseCore.Heap2.fst(32,23-32,41)
       (iff
        ;; def=PulseCore.Heap.fsti(77,36-77,37); use=PulseCore.Heap2.fst(32,23-32,41)
        (BoxBool_proj_0 @x1)
        ;; def=PulseCore.Heap.fsti(77,52-77,70); use=PulseCore.Heap2.fst(32,23-32,41)
        (= @x0 (PulseCore.Heap.core_ref_null Dummy_value))))
      ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.Heap2.fst(32,23-32,41)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.Heap2.fst(32,23-32,41)
       (iff
        ;; def=PulseCore.Heap2.fsti(68,36-68,37); use=PulseCore.Heap2.fst(32,23-32,41)
        (BoxBool_proj_0 @x1)
        ;; def=PulseCore.Heap2.fsti(68,52-68,70); use=PulseCore.Heap2.fst(32,23-32,41)
        (= @x0 (PulseCore.Heap2.core_ref_null Dummy_value)))))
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

; QUERY ID: (PulseCore.Heap2.core_ref_is_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.Heap.core_ref_is_null (Term) Term)
(declare-fun PulseCore.Heap2.core_ref_is_null (Term) Term)
(declare-fun PulseCore.Heap2.null (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.ref (Universe Term Term) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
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
(declare-fun Tm_refine_87d0062a275609e3a8533e2374a846bb (Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_f7b8b240fbda6914e72e607a72a8723d (Term) Term)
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for PulseCore.Heap2.core_ref_is_null
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(32,4-32,20); use=PulseCore.Heap2.fst(32,4-32,20)
  (forall ((@x0 Term))
   (! (= (PulseCore.Heap2.core_ref_is_null @x0) (PulseCore.Heap.core_ref_is_null @x0))
    :pattern ((PulseCore.Heap2.core_ref_is_null @x0))
    :qid equation_PulseCore.Heap2.core_ref_is_null))
  :named equation_PulseCore.Heap2.core_ref_is_null))
; Equation for PulseCore.Heap2.null
;;; Fact-ids: Name PulseCore.Heap2.null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(64,4-64,8); use=PulseCore.Heap2.fsti(64,4-64,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.null @u0 @x1 @x2) (PulseCore.Heap2.core_ref_null Dummy_value))
    :pattern ((PulseCore.Heap2.null @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.null))
  :named equation_PulseCore.Heap2.null))
; Equation for PulseCore.Heap2.ref
;;; Fact-ids: Name PulseCore.Heap2.ref; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(58,4-58,7); use=PulseCore.Heap2.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.ref @u0 @x1 @x2) PulseCore.Heap2.core_ref)
    :pattern ((PulseCore.Heap2.ref @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.ref))
  :named equation_PulseCore.Heap2.ref))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; haseq for Tm_refine_87d0062a275609e3a8533e2374a846bb
;;; Fact-ids: Name PulseCore.Heap.core_ref_is_null; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(77,36-77,72); use=PulseCore.Heap.fsti(77,36-77,72)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_87d0062a275609e3a8533e2374a846bb @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_87d0062a275609e3a8533e2374a846bb @x0))))
    :qid haseqTm_refine_87d0062a275609e3a8533e2374a846bb))
  :named haseqTm_refine_87d0062a275609e3a8533e2374a846bb))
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
; haseq for Tm_refine_f7b8b240fbda6914e72e607a72a8723d
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fst(32,4-32,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0))))
    :qid haseqTm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named haseqTm_refine_f7b8b240fbda6914e72e607a72a8723d))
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
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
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
;;; Fact-ids: Name PulseCore.Heap.core_ref_is_null; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(77,36-77,72); use=PulseCore.Heap.fsti(77,36-77,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_87d0062a275609e3a8533e2374a846bb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.Heap.fsti(77,45-77,70); use=PulseCore.Heap.fsti(77,45-77,70)
      (iff
       ;; def=PulseCore.Heap.fsti(77,36-77,37); use=PulseCore.Heap.fsti(77,45-77,46)
       (BoxBool_proj_0 @x1)
       ;; def=PulseCore.Heap.fsti(77,52-77,70); use=PulseCore.Heap.fsti(77,52-77,70)
       (= @x2 (PulseCore.Heap.core_ref_null Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_87d0062a275609e3a8533e2374a846bb @x2)))
    :qid refinement_interpretation_Tm_refine_87d0062a275609e3a8533e2374a846bb))
  :named refinement_interpretation_Tm_refine_87d0062a275609e3a8533e2374a846bb))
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
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fst(32,4-32,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.Heap2.fst(32,4-32,20)
      (iff
       ;; def=PulseCore.Heap2.fsti(68,36-68,37); use=PulseCore.Heap2.fst(32,4-32,20)
       (BoxBool_proj_0 @x1)
       ;; def=PulseCore.Heap2.fsti(68,52-68,70); use=PulseCore.Heap2.fst(32,4-32,20)
       (= @x2 (PulseCore.Heap2.core_ref_null Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x2)))
    :qid refinement_interpretation_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named refinement_interpretation_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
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
;;; Fact-ids: Name PulseCore.Heap.core_ref_is_null; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(77,36-77,72); use=PulseCore.Heap.fsti(77,36-77,72)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_87d0062a275609e3a8533e2374a846bb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_87d0062a275609e3a8533e2374a846bb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_87d0062a275609e3a8533e2374a846bb))
  :named refinement_kinding_Tm_refine_87d0062a275609e3a8533e2374a846bb))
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
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fst(32,4-32,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named refinement_kinding_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.core_ref_is_null; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(77,4-77,20); use=PulseCore.Heap.fsti(77,4-77,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Heap.core_ref)
     (HasType (PulseCore.Heap.core_ref_is_null @x0) (Tm_refine_87d0062a275609e3a8533e2374a846bb @x0)))
    :pattern ((PulseCore.Heap.core_ref_is_null @x0))
    :qid typing_PulseCore.Heap.core_ref_is_null))
  :named typing_PulseCore.Heap.core_ref_is_null))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(32,4-32,20); use=PulseCore.Heap2.fst(32,4-32,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Heap2.core_ref)
     (HasType
      (PulseCore.Heap2.core_ref_is_null @x0)
      (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0)))
    :pattern ((PulseCore.Heap2.core_ref_is_null @x0))
    :qid typing_PulseCore.Heap2.core_ref_is_null))
  :named typing_PulseCore.Heap2.core_ref_is_null))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(64,4-64,8); use=PulseCore.Heap2.fsti(64,4-64,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (PulseCore.Heap2.null @u0 @x1 @x2) (PulseCore.Heap2.ref @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap2.null @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.null))
  :named typing_PulseCore.Heap2.null))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.ref; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(58,4-58,7); use=PulseCore.Heap2.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (PulseCore.Heap2.ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((PulseCore.Heap2.ref @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.ref))
  :named typing_PulseCore.Heap2.ref))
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
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (r: PulseCore.Heap2.ref a pcm).
;   (* - Could not prove post-condition *)
;   (PulseCore.Heap2.core_ref_is_null r <==> r == PulseCore.Heap2.core_ref_null) ==>
;   (PulseCore.Heap2.core_ref_is_null r <==> r == PulseCore.Heap2.null)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_null’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (PulseCore.Heap2.ref a @x0 @x1))
       ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.Heap2.fsti(72,84-72,102)
       (iff
        ;; def=PulseCore.Heap2.fsti(68,36-68,37); use=PulseCore.Heap2.fsti(72,84-72,102)
        (BoxBool_proj_0 (PulseCore.Heap2.core_ref_is_null @x2))
        ;; def=PulseCore.Heap2.fsti(68,52-68,70); use=PulseCore.Heap2.fsti(72,84-72,102)
        (= @x2 (PulseCore.Heap2.core_ref_null Dummy_value))))
      ;; def=PulseCore.Heap2.fsti(72,63-72,79); use=PulseCore.Heap2.fsti(72,84-72,102)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(72,63-72,79); use=PulseCore.Heap2.fsti(72,84-72,102)
       (iff
        ;; def=PulseCore.Heap2.fsti(72,56-72,57); use=PulseCore.Heap2.fsti(72,84-72,102)
        (BoxBool_proj_0 (PulseCore.Heap2.core_ref_is_null @x2))
        ;; def=PulseCore.Heap2.fsti(72,70-72,79); use=PulseCore.Heap2.fsti(72,84-72,102)
        (= @x2 (PulseCore.Heap2.null a @x0 @x1)))))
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

; QUERY ID: (PulseCore.Heap2.is_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun PulseCore.Heap.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
; Equation for PulseCore.Heap2.disjoint
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(34,4-34,12); use=PulseCore.Heap2.fst(34,4-34,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.disjoint @u0 @x1 @x2)
     (Prims.l_and
      (PulseCore.Heap.disjoint
       @u0
       (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1)
       (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x2))
      (PulseCore.Heap.disjoint
       @u0
       (FStar.Ghost.reveal
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
       (FStar.Ghost.reveal
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x2)))))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Heap2.disjoint))
  :named defn_equation_PulseCore.Heap2.disjoint))
; Equation for PulseCore.Heap2.disjoint
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(34,4-34,12); use=PulseCore.Heap2.fst(34,4-34,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Heap2.disjoint @u0 @x1 @x2))
     ;; def=PulseCore.Heap2.fst(35,2-35,68); use=PulseCore.Heap2.fst(35,2-35,68)
     (and
      ;; def=PulseCore.Heap2.fst(35,2-35,36); use=PulseCore.Heap2.fst(35,2-35,36)
      (Valid
       ;; def=PulseCore.Heap2.fst(35,2-35,36); use=PulseCore.Heap2.fst(35,2-35,36)
       (PulseCore.Heap.disjoint
        @u0
        (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1)
        (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x2)))
      ;; def=PulseCore.Heap2.fst(35,40-35,68); use=PulseCore.Heap2.fst(35,40-35,68)
      (Valid
       ;; def=PulseCore.Heap2.fst(35,40-35,68); use=PulseCore.Heap2.fst(35,40-35,68)
       (PulseCore.Heap.disjoint
        @u0
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x2))))))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.disjoint))
  :named equation_PulseCore.Heap2.disjoint))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: PulseCore.Heap.disjoint_sym
;;; Fact-ids: Name PulseCore.Heap.disjoint_sym; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     ;; def=PulseCore.Heap.fsti(95,10-95,46); use=PulseCore.Heap.fsti(95,10-95,46)
     (iff
      ;; def=PulseCore.Heap.fsti(95,11-95,25); use=PulseCore.Heap.fsti(95,11-95,25)
      (Valid
       ;; def=PulseCore.Heap.fsti(95,11-95,25); use=PulseCore.Heap.fsti(95,11-95,25)
       (PulseCore.Heap.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap.fsti(95,31-95,45); use=PulseCore.Heap.fsti(95,31-95,45)
      (Valid
       ;; def=PulseCore.Heap.fsti(95,31-95,45); use=PulseCore.Heap.fsti(95,31-95,45)
       (PulseCore.Heap.disjoint @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.disjoint_sym))
  :named lemma_PulseCore.Heap.disjoint_sym))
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
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(91,4-91,12); use=PulseCore.Heap.fsti(91,4-91,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType (PulseCore.Heap.disjoint @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.disjoint))
  :named typing_PulseCore.Heap.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(34,4-34,12); use=PulseCore.Heap2.fst(34,4-34,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.disjoint @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.disjoint))
  :named typing_PulseCore.Heap2.disjoint))
(push) ;; push{1
; universe local constant
(declare-fun h () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h0: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.disjoint h0 h1 <==> PulseCore.Heap2.disjoint h1 h0) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let disjoint_sym’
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
      (and (HasType @x0 (PulseCore.Heap2.heap h)) (HasType @x1 (PulseCore.Heap2.heap h)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(37,25-37,27)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.Heap2.fst(37,25-37,27)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.Heap2.fst(37,25-37,27)
               (iff
                ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fst(37,25-37,27)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fst(37,25-37,27)
                 (PulseCore.Heap2.disjoint h @x0 @x1))
                ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fst(37,25-37,27)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fst(37,25-37,27)
                 (PulseCore.Heap2.disjoint h @x1 @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(37,25-37,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(37,25-37,27)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(37,25-37,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(37,25-37,27)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (PulseCore.Heap2.disjoint_sym, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.join (Universe Term Term) Term)
(declare-fun Tm_refine_8e674d733943b7a0a4e1fd1da53454ca (Universe Term) Term)
; haseq for Tm_refine_8e674d733943b7a0a4e1fd1da53454ca
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap.fsti(99,23-99,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 60)) (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 60)) (PulseCore.Heap.heap @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 60)) (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1))))
    :qid haseqTm_refine_8e674d733943b7a0a4e1fd1da53454ca))
  :named haseqTm_refine_8e674d733943b7a0a4e1fd1da53454ca))
; Lemma: PulseCore.Heap2.disjoint_sym
;;; Fact-ids: Name PulseCore.Heap2.disjoint_sym; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     ;; def=PulseCore.Heap2.fsti(79,10-79,46); use=PulseCore.Heap2.fst(37,4-37,16)
     (iff
      ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fst(37,4-37,16)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,11-79,25); use=PulseCore.Heap2.fst(37,4-37,16)
       (PulseCore.Heap2.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fst(37,4-37,16)
      (Valid
       ;; def=PulseCore.Heap2.fsti(79,31-79,45); use=PulseCore.Heap2.fst(37,4-37,16)
       (PulseCore.Heap2.disjoint @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap2.disjoint_sym))
  :named lemma_PulseCore.Heap2.disjoint_sym))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap.fsti(99,23-99,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap.fsti(99,36-99,50)
      (Valid
       ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap.fsti(99,36-99,50)
       (PulseCore.Heap.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
  :named refinement_interpretation_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap.fsti(99,23-99,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1) (Tm_type (U_succ (U_unif 60))))
    :pattern
     ((HasType (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1) (Tm_type (U_succ (U_unif 60)))))
    :qid refinement_kinding_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
  :named refinement_kinding_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(99,4-99,8); use=PulseCore.Heap.fsti(99,4-99,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1)))
     (HasType (PulseCore.Heap.join @u0 @x1 @x2) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap.join @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.join))
  :named typing_PulseCore.Heap.join))
(push) ;; push{1
; universe local constant
(declare-fun h () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1) (Tm_type (U_succ (U_unif 71))))
    :pattern
     ((HasType (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1) (Tm_type (U_succ (U_unif 71)))))
    :qid refinement_kinding_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_kinding_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(38,4-38,8)
      (Valid
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(38,4-38,8)
       (PulseCore.Heap2.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; haseq for Tm_refine_f75e9821ae38e795e83d7c021c9ff31c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 71)) (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 71)) (PulseCore.Heap2.heap @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 71)) (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1))))
    :qid haseqTm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named haseqTm_refine_f75e9821ae38e795e83d7c021c9ff31c))
(declare-fun Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap2.fst(39,15-39,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u0 @x1) (Tm_type (U_succ (U_unif 76))))
    :pattern
     ((HasType (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u0 @x1) (Tm_type (U_succ (U_unif 76)))))
    :qid refinement_kinding_Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
  :named refinement_kinding_Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap2.fst(39,15-39,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(39,15-39,19)
      (Valid
       ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(39,15-39,19)
       (PulseCore.Heap.disjoint @u2 (PulseCore.Heap2.__proj__Mkheap__item__concrete @u2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
  :named refinement_interpretation_Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
; haseq for Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap2.fst(39,15-39,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 76)) (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 76)) (PulseCore.Heap.heap @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 76)) (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 @u0 @x1))))
    :qid haseqTm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
  :named haseqTm_refine_ba780db62dde7e6daa16afdb9f8d8c81))
; Encoding query formula : forall (h0: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint h0 h1}).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap.disjoint h0.concrete h1.concrete /\
;   (forall (return_val: h1: PulseCore.Heap.heap{PulseCore.Heap.disjoint h0.concrete h1}).
;       return_val == h1.concrete ==>
;       (forall (any_result: PulseCore.Heap.heap).
;           PulseCore.Heap.join h0.concrete h1.concrete == any_result ==>
;           (forall (any_result: PulseCore.Heap.heap).
;               h0.ghost == any_result ==>
;               (forall (any_result: PulseCore.Heap.heap).
;                   h1.ghost == any_result ==> PulseCore.Heap.disjoint h0.ghost h1.ghost))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join’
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
       (HasType @x0 (PulseCore.Heap2.heap h))
       (HasType @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c h @x0)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(39,2-40,35)
      (and
       ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(39,32-39,43)
       (or
        label_1
        ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(39,32-39,43)
        (Valid
         ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(39,32-39,43)
         (PulseCore.Heap.disjoint
          h
          (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x0)
          (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x1))))
       ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap2.fst(39,2-40,35)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_ba780db62dde7e6daa16afdb9f8d8c81 h @x0))
           ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap2.fst(39,2-40,35)
           (= @x2 (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x1)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(39,2-40,35)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (PulseCore.Heap.heap h))
              ;; def=PulseCore.Heap2.fst(10,2-39,43); use=PulseCore.Heap2.fst(39,2-40,35)
              (=
               (PulseCore.Heap.join
                h
                (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x0)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x1))
               @x3))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(39,2-40,35)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (PulseCore.Heap.heap h))
                 ;; def=PulseCore.Heap.fsti(99,10-99,12); use=PulseCore.Heap2.fst(39,2-40,35)
                 (=
                  (FStar.Ghost.reveal
                   (U_succ h)
                   (PulseCore.Heap.heap h)
                   (PulseCore.Heap2.__proj__Mkheap__item__ghost h @x0))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(39,2-40,35)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (PulseCore.Heap.heap h))
                    ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap2.fst(40,12-40,34)
                    (=
                     (FStar.Ghost.reveal
                      (U_succ h)
                      (PulseCore.Heap.heap h)
                      (PulseCore.Heap2.__proj__Mkheap__item__ghost h @x1))
                     @x5))
                   ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(40,26-40,34)
                   (or
                    label_2
                    ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(40,26-40,34)
                    (Valid
                     ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap2.fst(40,26-40,34)
                     (PulseCore.Heap.disjoint
                      h
                      (FStar.Ghost.reveal
                       (U_succ h)
                       (PulseCore.Heap.heap h)
                       (PulseCore.Heap2.__proj__Mkheap__item__ghost h @x0))
                      (FStar.Ghost.reveal
                       (U_succ h)
                       (PulseCore.Heap.heap h)
                       (PulseCore.Heap2.__proj__Mkheap__item__ghost h @x1))))))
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

; QUERY ID: (PulseCore.Heap2.join, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for PulseCore.Heap2.join
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(38,4-38,8); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.join @u0 @x1 @x2)
     (PulseCore.Heap2.Mkheap
      @u0
      (PulseCore.Heap.join
       @u0
       (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1)
       (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x2))
      (FStar.Ghost.hide
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (PulseCore.Heap.join
        @u0
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x2))))))
    :pattern ((PulseCore.Heap2.join @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.join))
  :named equation_PulseCore.Heap2.join))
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
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(38,4-38,8)
      (Valid
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(38,4-38,8)
       (PulseCore.Heap2.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_interpretation_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(38,4-38,8); use=PulseCore.Heap2.fst(38,4-38,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1)))
     (HasType (PulseCore.Heap2.join @u0 @x1 @x2) (PulseCore.Heap2.heap @u0)))
    :pattern ((PulseCore.Heap2.join @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.join))
  :named typing_PulseCore.Heap2.join))
(push) ;; push{1
; universe local constant
(declare-fun uu___200 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m0: PulseCore.Heap2.heap) (m1: PulseCore.Heap2.heap).
;   (forall (_: Prims.squash (PulseCore.Heap2.disjoint m0 m1)).
;       (* - Could not prove post-condition *)
;       PulseCore.Heap2.disjoint m0 m1 /\
;       (forall (any_result: PulseCore.Heap2.heap).
;           m1 == any_result ==>
;           (forall (any_result: PulseCore.Heap2.heap).
;               PulseCore.Heap2.join m0 m1 == any_result ==> PulseCore.Heap2.disjoint m1 m0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       PulseCore.Heap2.disjoint m0 m1 /\
;       (forall (pure_result: Prims.unit).
;           PulseCore.Heap2.join m0 m1 == PulseCore.Heap2.join m1 m0 ==> p pure_result) ==>
;       PulseCore.Heap.disjoint m0.concrete m1.concrete /\
;       (forall (pure_result: Prims.unit).
;           PulseCore.Heap.disjoint m1.concrete m0.concrete /\
;           PulseCore.Heap.join m0.concrete m1.concrete == PulseCore.Heap.join m1.concrete m0.concrete ==>
;           (forall (any_result: PulseCore.Heap.heap).
;               m0.ghost == any_result ==>
;               (forall (any_result: PulseCore.Heap.heap).
;                   m1.ghost == any_result ==>
;                   PulseCore.Heap.disjoint m0.ghost m1.ghost /\
;                   (forall (pure_result: Prims.unit).
;                       PulseCore.Heap.disjoint m1.ghost m0.ghost /\
;                       PulseCore.Heap.join m0.ghost m1.ghost == PulseCore.Heap.join m1.ghost m0.ghost ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_commutative'’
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
       (HasType @x0 (PulseCore.Heap2.heap uu___200))
       (HasType @x1 (PulseCore.Heap2.heap uu___200)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.Heap2.fst(49,4-50,40); use=PulseCore.Heap2.fst(49,4-50,40)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Prims.squash (PulseCore.Heap2.disjoint uu___200 @x0 @x1)))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(49,4-50,40)
          (and
           ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(47,14-47,16)
           (or
            label_1
            ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(49,4-50,40)
            (Valid
             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(49,4-50,40)
             (PulseCore.Heap2.disjoint uu___200 @x0 @x1)))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(49,4-50,40)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (PulseCore.Heap2.heap uu___200))
               ;; def=PulseCore.Heap2.fsti(83,24-83,26); use=PulseCore.Heap2.fst(49,4-50,40)
               (= @x1 @x3))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(49,4-50,40)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (PulseCore.Heap2.heap uu___200))
                  ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap2.fst(49,4-50,40)
                  (= (PulseCore.Heap2.join uu___200 @x0 @x1) @x4))
                 ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(47,28-47,30)
                 (or
                  label_2
                  ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(49,4-50,40)
                  (Valid
                   ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(49,4-50,40)
                   (PulseCore.Heap2.disjoint uu___200 @x1 @x0))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=PulseCore.Heap2.fst(45,6-45,20); use=PulseCore.Heap2.fst(49,4-50,40)
           (Valid
            ;; def=PulseCore.Heap2.fst(45,6-45,20); use=PulseCore.Heap2.fst(49,4-50,40)
            (PulseCore.Heap2.disjoint uu___200 @x0 @x1))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(49,4-50,40)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=PulseCore.Heap2.fst(47,6-47,30); use=PulseCore.Heap2.fst(49,4-50,40)
               (or
                label_4
                ;; def=PulseCore.Heap2.fst(47,6-47,30); use=PulseCore.Heap2.fst(49,4-50,40)
                (= (PulseCore.Heap2.join uu___200 @x0 @x1) (PulseCore.Heap2.join uu___200 @x1 @x0))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(49,4-50,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(49,4-50,40)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(49,4-50,40)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(49,4-50,40)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(49,6-49,22)
          (and
           ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(49,6-49,22)
           (or
            label_5
            ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(49,6-49,22)
            (Valid
             ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(49,6-49,22)
             (PulseCore.Heap.disjoint
              uu___200
              (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x0)
              (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x1))))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(49,6-49,22)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.unit)
               ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(49,6-49,22)
               (Valid
                ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(49,6-49,22)
                (PulseCore.Heap.disjoint
                 uu___200
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x1)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x0)))
               ;; def=PulseCore.Heap.fsti(108,7-108,31); use=PulseCore.Heap2.fst(49,6-49,22)
               (=
                (PulseCore.Heap.join
                 uu___200
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x0)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x1))
                (PulseCore.Heap.join
                 uu___200
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x1)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___200 @x0))))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(49,4-50,40)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (PulseCore.Heap.heap uu___200))
                  ;; def=PulseCore.Heap.fsti(102,22-102,24); use=PulseCore.Heap2.fst(49,4-50,40)
                  (=
                   (FStar.Ghost.reveal
                    (U_succ uu___200)
                    (PulseCore.Heap.heap uu___200)
                    (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x0))
                   @x4))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(49,4-50,40)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (PulseCore.Heap.heap uu___200))
                     ;; def=PulseCore.Heap.fsti(102,25-102,27); use=PulseCore.Heap2.fst(49,4-50,40)
                     (=
                      (FStar.Ghost.reveal
                       (U_succ uu___200)
                       (PulseCore.Heap.heap uu___200)
                       (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x1))
                      @x5))
                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(50,6-50,22)
                    (and
                     ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(50,6-50,22)
                     (or
                      label_6
                      ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(50,6-50,22)
                      (Valid
                       ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(50,6-50,22)
                       (PulseCore.Heap.disjoint
                        uu___200
                        (FStar.Ghost.reveal
                         (U_succ uu___200)
                         (PulseCore.Heap.heap uu___200)
                         (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x0))
                        (FStar.Ghost.reveal
                         (U_succ uu___200)
                         (PulseCore.Heap.heap uu___200)
                         (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x1)))))
                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(50,6-50,22)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.unit)
                         ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(50,6-50,22)
                         (Valid
                          ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(50,6-50,22)
                          (PulseCore.Heap.disjoint
                           uu___200
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x1))
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x0))))
                         ;; def=PulseCore.Heap.fsti(108,7-108,31); use=PulseCore.Heap2.fst(50,6-50,22)
                         (=
                          (PulseCore.Heap.join
                           uu___200
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x0))
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x1)))
                          (PulseCore.Heap.join
                           uu___200
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x1))
                           (FStar.Ghost.reveal
                            (U_succ uu___200)
                            (PulseCore.Heap.heap uu___200)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___200 @x0)))))
                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(50,6-50,22)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(50,6-50,22)
                         (ApplyTT @x2 @x6)))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.join_commutative', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: PulseCore.Heap2.join_commutative'
;;; Fact-ids: Name PulseCore.Heap2.join_commutative'; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (PulseCore.Heap2.heap @u0))
      ;; def=PulseCore.Heap2.fst(45,6-45,20); use=PulseCore.Heap2.fst(45,6-45,20)
      (Valid
       ;; def=PulseCore.Heap2.fst(45,6-45,20); use=PulseCore.Heap2.fst(45,6-45,20)
       (PulseCore.Heap2.disjoint @u0 @x1 @x2)))
     ;; def=PulseCore.Heap2.fst(47,6-47,30); use=PulseCore.Heap2.fst(47,6-47,30)
     (= (PulseCore.Heap2.join @u0 @x1 @x2) (PulseCore.Heap2.join @u0 @x2 @x1)))
    :pattern ((PulseCore.Heap2.join @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap2.join_commutative_))
  :named lemma_PulseCore.Heap2.join_commutative_))
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h0: PulseCore.Heap2.heap)
;   (h1: PulseCore.Heap2.heap)
;   (_: Prims.squash (PulseCore.Heap2.disjoint h0 h1)).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.disjoint h1 h0 ==>
;   PulseCore.Heap2.disjoint h0 h1 /\
;   (forall (any_result: PulseCore.Heap2.heap).
;       h1 == any_result ==>
;       (forall (any_result: PulseCore.Heap2.heap).
;           PulseCore.Heap2.join h0 h1 == any_result ==> PulseCore.Heap2.disjoint h1 h0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Heap2.join_commutative’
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
   ;; def=PulseCore.Heap2.fsti(86,0-92,33); use=PulseCore.Heap2.fsti(86,0-92,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (PulseCore.Heap2.heap uu___66))
       (HasType @x1 (PulseCore.Heap2.heap uu___66))
       (HasType @x2 (Prims.squash (PulseCore.Heap2.disjoint uu___66 @x0 @x1)))
       ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fsti(91,7-91,21)
       (Valid
        ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fsti(91,7-91,21)
        (PulseCore.Heap2.disjoint uu___66 @x1 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(91,6-92,32)
      (and
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,15-92,17)
       (or
        label_1
        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,15-92,17)
        (Valid
         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,15-92,17)
         (PulseCore.Heap2.disjoint uu___66 @x0 @x1)))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(91,6-92,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (PulseCore.Heap2.heap uu___66))
           ;; def=PulseCore.Heap2.fsti(83,24-86,27); use=PulseCore.Heap2.fsti(91,6-92,32)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(91,6-92,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (PulseCore.Heap2.heap uu___66))
              ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap2.fsti(91,6-92,32)
              (= (PulseCore.Heap2.join uu___66 @x0 @x1) @x4))
             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,29-92,31)
             (or
              label_2
              ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,29-92,31)
              (Valid
               ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(92,29-92,31)
               (PulseCore.Heap2.disjoint uu___66 @x1 @x0))))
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

; QUERY ID: (PulseCore.Heap2.join_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h0: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap2.disjoint h0 h1 /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.disjoint h1 h0 /\ PulseCore.Heap2.join h0 h1 == PulseCore.Heap2.join h1 h0 ==>
;         p pure_result) ==>
;     PulseCore.Heap.disjoint h0.concrete h1.concrete /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap.disjoint h1.concrete h0.concrete /\
;         PulseCore.Heap.join h0.concrete h1.concrete == PulseCore.Heap.join h1.concrete h0.concrete ==>
;         (forall (any_result: PulseCore.Heap.heap).
;             h0.ghost == any_result ==>
;             (forall (any_result: PulseCore.Heap.heap).
;                 h1.ghost == any_result ==>
;                 PulseCore.Heap.disjoint h0.ghost h1.ghost /\
;                 (forall (pure_result: Prims.unit).
;                     PulseCore.Heap.disjoint h1.ghost h0.ghost /\
;                     PulseCore.Heap.join h0.ghost h1.ghost == PulseCore.Heap.join h1.ghost h0.ghost ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_commutative’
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
      (and (HasType @x0 (PulseCore.Heap2.heap uu___66)) (HasType @x1 (PulseCore.Heap2.heap uu___66)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.Heap2.fst(53,2-54,38)
          (Valid
           ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.Heap2.fst(53,2-54,38)
           (PulseCore.Heap2.disjoint uu___66 @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(53,2-54,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fst(53,2-54,38)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fst(53,2-54,38)
               (Valid
                ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fst(53,2-54,38)
                (PulseCore.Heap2.disjoint uu___66 @x1 @x0)))
              ;; def=PulseCore.Heap2.fsti(92,7-92,31); use=PulseCore.Heap2.fst(53,2-54,38)
              (or
               label_3
               ;; def=PulseCore.Heap2.fsti(92,7-92,31); use=PulseCore.Heap2.fst(53,2-54,38)
               (= (PulseCore.Heap2.join uu___66 @x0 @x1) (PulseCore.Heap2.join uu___66 @x1 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(53,2-54,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(53,2-54,38)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(53,2-54,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(53,2-54,38)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(53,4-53,20)
         (and
          ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(53,4-53,20)
          (or
           label_4
           ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(53,4-53,20)
           (Valid
            ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(53,4-53,20)
            (PulseCore.Heap.disjoint
             uu___66
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x0)
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x1))))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(53,4-53,20)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(53,4-53,20)
              (Valid
               ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(53,4-53,20)
               (PulseCore.Heap.disjoint
                uu___66
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x1)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x0)))
              ;; def=PulseCore.Heap.fsti(108,7-108,31); use=PulseCore.Heap2.fst(53,4-53,20)
              (=
               (PulseCore.Heap.join
                uu___66
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x0)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x1))
               (PulseCore.Heap.join
                uu___66
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x1)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___66 @x0))))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(53,2-54,38)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (PulseCore.Heap.heap uu___66))
                 ;; def=PulseCore.Heap.fsti(102,22-102,24); use=PulseCore.Heap2.fst(53,2-54,38)
                 (=
                  (FStar.Ghost.reveal
                   (U_succ uu___66)
                   (PulseCore.Heap.heap uu___66)
                   (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x0))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(53,2-54,38)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (PulseCore.Heap.heap uu___66))
                    ;; def=PulseCore.Heap.fsti(102,25-102,27); use=PulseCore.Heap2.fst(53,2-54,38)
                    (=
                     (FStar.Ghost.reveal
                      (U_succ uu___66)
                      (PulseCore.Heap.heap uu___66)
                      (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x1))
                     @x5))
                   ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(54,4-54,20)
                   (and
                    ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(54,4-54,20)
                    (or
                     label_5
                     ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(54,4-54,20)
                     (Valid
                      ;; def=PulseCore.Heap.fsti(105,6-105,20); use=PulseCore.Heap2.fst(54,4-54,20)
                      (PulseCore.Heap.disjoint
                       uu___66
                       (FStar.Ghost.reveal
                        (U_succ uu___66)
                        (PulseCore.Heap.heap uu___66)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x0))
                       (FStar.Ghost.reveal
                        (U_succ uu___66)
                        (PulseCore.Heap.heap uu___66)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x1)))))
                    ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(54,4-54,20)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(54,4-54,20)
                        (Valid
                         ;; def=PulseCore.Heap.fsti(107,7-107,21); use=PulseCore.Heap2.fst(54,4-54,20)
                         (PulseCore.Heap.disjoint
                          uu___66
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x1))
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x0))))
                        ;; def=PulseCore.Heap.fsti(108,7-108,31); use=PulseCore.Heap2.fst(54,4-54,20)
                        (=
                         (PulseCore.Heap.join
                          uu___66
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x0))
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x1)))
                         (PulseCore.Heap.join
                          uu___66
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x1))
                          (FStar.Ghost.reveal
                           (U_succ uu___66)
                           (PulseCore.Heap.heap uu___66)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___66 @x0)))))
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(54,4-54,20)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(54,4-54,20)
                        (ApplyTT @x2 @x6)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.join_commutative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___101 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (h0: PulseCore.Heap2.heap)
;   (h1: PulseCore.Heap2.heap)
;   (h2: PulseCore.Heap2.heap)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.disjoint h1 h2 /\ PulseCore.Heap2.disjoint h0 (PulseCore.Heap2.join h1 h2) ==>
;   (PulseCore.Heap2.disjoint h0 h1 /\ PulseCore.Heap2.disjoint h0 h2 ==>
;     PulseCore.Heap2.disjoint h0 h1) /\
;   (PulseCore.Heap2.disjoint h0 h1 /\ PulseCore.Heap2.disjoint h0 h2 /\
;     PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h1) h2 ==>
;     PulseCore.Heap2.disjoint h0 h2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Heap2.disjoint_join’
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
   ;; def=PulseCore.Heap2.fsti(95,0-101,36); use=PulseCore.Heap2.fsti(95,0-101,36)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (PulseCore.Heap2.heap uu___101))
       (HasType @x1 (PulseCore.Heap2.heap uu___101))
       (HasType @x2 (PulseCore.Heap2.heap uu___101))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fsti(96,11-96,25)
       (Valid
        ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fsti(96,11-96,25)
        (PulseCore.Heap2.disjoint uu___101 @x1 @x2))
       ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fsti(97,11-97,35)
       (Valid
        ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fsti(97,11-97,35)
        (PulseCore.Heap2.disjoint uu___101 @x0 (PulseCore.Heap2.join uu___101 @x1 @x2))))
      ;; def=PulseCore.Heap2.fsti(95,22-100,35); use=PulseCore.Heap2.fsti(98,11-101,31)
      (and
       (implies
        ;; def=PulseCore.Heap2.fsti(98,11-99,25); use=PulseCore.Heap2.fsti(98,11-99,25)
        (and
         ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fsti(98,11-98,25)
         (Valid
          ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fsti(98,11-98,25)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x1))
         ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fsti(99,11-99,25)
         (Valid
          ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fsti(99,11-99,25)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x2)))
        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(100,29-100,31)
        (or
         label_1
         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(100,29-100,31)
         (Valid
          ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(100,29-100,31)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x1))))
       (implies
        ;; def=PulseCore.Heap2.fsti(98,11-100,35); use=PulseCore.Heap2.fsti(98,11-100,35)
        (and
         ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fsti(98,11-98,25)
         (Valid
          ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fsti(98,11-98,25)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x1))
         ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fsti(99,11-99,25)
         (Valid
          ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fsti(99,11-99,25)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x2))
         ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fsti(100,11-100,35)
         (Valid
          ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fsti(100,11-100,35)
          (PulseCore.Heap2.disjoint uu___101 (PulseCore.Heap2.join uu___101 @x0 @x1) @x2)))
        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(101,29-101,31)
        (or
         label_2
         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(101,29-101,31)
         (Valid
          ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(101,29-101,31)
          (PulseCore.Heap2.disjoint uu___101 @x0 @x2))))))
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

; QUERY ID: (PulseCore.Heap2.disjoint_join, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___101 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h0: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap) (h2: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.disjoint h1 h2 /\ PulseCore.Heap2.disjoint h0 (PulseCore.Heap2.join h1 h2) ==>
;           PulseCore.Heap2.disjoint h0 h1 /\ PulseCore.Heap2.disjoint h0 h2 /\
;           PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h1) h2 /\
;           PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h2) h1) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap.disjoint h1.concrete h2.concrete /\
;           PulseCore.Heap.disjoint h0.concrete (PulseCore.Heap.join h1.concrete h2.concrete) ==>
;           PulseCore.Heap.disjoint h0.concrete h1.concrete /\
;           PulseCore.Heap.disjoint h0.concrete h2.concrete /\
;           PulseCore.Heap.disjoint (PulseCore.Heap.join h0.concrete h1.concrete) h2.concrete /\
;           PulseCore.Heap.disjoint (PulseCore.Heap.join h0.concrete h2.concrete) h1.concrete) ==>
;         (forall (any_result: PulseCore.Heap.heap).
;             h0.ghost == any_result ==>
;             (forall (any_result: PulseCore.Heap.heap).
;                 h1.ghost == any_result ==>
;                 (forall (any_result: PulseCore.Heap.heap).
;                     h2.ghost == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (PulseCore.Heap.disjoint h1.ghost h2.ghost /\
;                           PulseCore.Heap.disjoint h0.ghost (PulseCore.Heap.join h1.ghost h2.ghost) ==>
;                           PulseCore.Heap.disjoint h0.ghost h1.ghost /\
;                           PulseCore.Heap.disjoint h0.ghost h2.ghost /\
;                           PulseCore.Heap.disjoint (PulseCore.Heap.join h0.ghost h1.ghost) h2.ghost /\
;                           PulseCore.Heap.disjoint (PulseCore.Heap.join h0.ghost h2.ghost) h1.ghost) ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let disjoint_join’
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
       (HasType @x0 (PulseCore.Heap2.heap uu___101))
       (HasType @x1 (PulseCore.Heap2.heap uu___101))
       (HasType @x2 (PulseCore.Heap2.heap uu___101)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(56,2-57,44)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=PulseCore.Heap2.fsti(96,11-97,35); use=PulseCore.Heap2.fst(56,2-57,44)
               (and
                ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fst(56,2-57,44)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fst(56,2-57,44)
                 (PulseCore.Heap2.disjoint uu___101 @x1 @x2))
                ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fst(56,2-57,44)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fst(56,2-57,44)
                 (PulseCore.Heap2.disjoint uu___101 @x0 (PulseCore.Heap2.join uu___101 @x1 @x2))))
               ;; def=PulseCore.Heap2.fsti(98,11-101,35); use=PulseCore.Heap2.fst(56,2-57,44)
               (and
                ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fst(56,2-57,44)
                (or
                 label_2
                 ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fst(56,2-57,44)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fst(56,2-57,44)
                  (PulseCore.Heap2.disjoint uu___101 @x0 @x1)))
                ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fst(56,2-57,44)
                (or
                 label_3
                 ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fst(56,2-57,44)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fst(56,2-57,44)
                  (PulseCore.Heap2.disjoint uu___101 @x0 @x2)))
                ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fst(56,2-57,44)
                (or
                 label_4
                 ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fst(56,2-57,44)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fst(56,2-57,44)
                  (PulseCore.Heap2.disjoint uu___101 (PulseCore.Heap2.join uu___101 @x0 @x1) @x2)))
                ;; def=PulseCore.Heap2.fsti(101,11-101,35); use=PulseCore.Heap2.fst(56,2-57,44)
                (or
                 label_5
                 ;; def=PulseCore.Heap2.fsti(101,11-101,35); use=PulseCore.Heap2.fst(56,2-57,44)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(101,11-101,35); use=PulseCore.Heap2.fst(56,2-57,44)
                  (PulseCore.Heap2.disjoint uu___101 (PulseCore.Heap2.join uu___101 @x0 @x2) @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(56,2-57,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(56,2-57,44)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(56,2-57,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(56,2-57,44)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(56,4-56,17)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=PulseCore.Heap.fsti(112,10-117,36); use=PulseCore.Heap2.fst(56,4-56,17)
             (implies
              ;; def=PulseCore.Heap.fsti(112,11-113,35); use=PulseCore.Heap2.fst(56,4-56,17)
              (and
               ;; def=PulseCore.Heap.fsti(112,11-112,25); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(112,11-112,25); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x1)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x2)))
               ;; def=PulseCore.Heap.fsti(113,11-113,35); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(113,11-113,35); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x0)
                 (PulseCore.Heap.join
                  uu___101
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x1)
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x2)))))
              ;; def=PulseCore.Heap.fsti(114,11-117,35); use=PulseCore.Heap2.fst(56,4-56,17)
              (and
               ;; def=PulseCore.Heap.fsti(114,11-114,25); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(114,11-114,25); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x0)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x1)))
               ;; def=PulseCore.Heap.fsti(115,11-115,25); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(115,11-115,25); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x0)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x2)))
               ;; def=PulseCore.Heap.fsti(116,11-116,35); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(116,11-116,35); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap.join
                  uu___101
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x0)
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x1))
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x2)))
               ;; def=PulseCore.Heap.fsti(117,11-117,35); use=PulseCore.Heap2.fst(56,4-56,17)
               (Valid
                ;; def=PulseCore.Heap.fsti(117,11-117,35); use=PulseCore.Heap2.fst(56,4-56,17)
                (PulseCore.Heap.disjoint
                 uu___101
                 (PulseCore.Heap.join
                  uu___101
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x0)
                  (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x2))
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___101 @x1))))))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(56,2-57,44)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (PulseCore.Heap.heap uu___101))
                ;; def=PulseCore.Heap.fsti(111,19-111,21); use=PulseCore.Heap2.fst(56,2-57,44)
                (=
                 (FStar.Ghost.reveal
                  (U_succ uu___101)
                  (PulseCore.Heap.heap uu___101)
                  (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                 @x5))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(56,2-57,44)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (PulseCore.Heap.heap uu___101))
                   ;; def=PulseCore.Heap.fsti(111,22-111,24); use=PulseCore.Heap2.fst(56,2-57,44)
                   (=
                    (FStar.Ghost.reveal
                     (U_succ uu___101)
                     (PulseCore.Heap.heap uu___101)
                     (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1))
                    @x6))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(56,2-57,44)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (PulseCore.Heap.heap uu___101))
                      ;; def=PulseCore.Heap.fsti(111,25-111,27); use=PulseCore.Heap2.fst(56,2-57,44)
                      (=
                       (FStar.Ghost.reveal
                        (U_succ uu___101)
                        (PulseCore.Heap.heap uu___101)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2))
                       @x7))
                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(57,4-57,17)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.unit)
                         ;; def=PulseCore.Heap.fsti(112,10-117,36); use=PulseCore.Heap2.fst(57,4-57,17)
                         (implies
                          ;; def=PulseCore.Heap.fsti(112,11-113,35); use=PulseCore.Heap2.fst(57,4-57,17)
                          (and
                           ;; def=PulseCore.Heap.fsti(112,11-112,25); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(112,11-112,25); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1))
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2))))
                           ;; def=PulseCore.Heap.fsti(113,11-113,35); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(113,11-113,35); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                             (PulseCore.Heap.join
                              uu___101
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1))
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2))))))
                          ;; def=PulseCore.Heap.fsti(114,11-117,35); use=PulseCore.Heap2.fst(57,4-57,17)
                          (and
                           ;; def=PulseCore.Heap.fsti(114,11-114,25); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(114,11-114,25); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1))))
                           ;; def=PulseCore.Heap.fsti(115,11-115,25); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(115,11-115,25); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2))))
                           ;; def=PulseCore.Heap.fsti(116,11-116,35); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(116,11-116,35); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (PulseCore.Heap.join
                              uu___101
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1)))
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2))))
                           ;; def=PulseCore.Heap.fsti(117,11-117,35); use=PulseCore.Heap2.fst(57,4-57,17)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(117,11-117,35); use=PulseCore.Heap2.fst(57,4-57,17)
                            (PulseCore.Heap.disjoint
                             uu___101
                             (PulseCore.Heap.join
                              uu___101
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x0))
                              (FStar.Ghost.reveal
                               (U_succ uu___101)
                               (PulseCore.Heap.heap uu___101)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x2)))
                             (FStar.Ghost.reveal
                              (U_succ uu___101)
                              (PulseCore.Heap.heap uu___101)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___101 @x1)))))))
                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(57,4-57,17)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(57,4-57,17)
                         (ApplyTT @x3 @x8)))
                       :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.disjoint_join, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___109 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(107,6-108,30); use=PulseCore.Heap2.fsti(105,4-105,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))
  :named refinement_kinding_Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(107,6-108,30); use=PulseCore.Heap2.fsti(105,4-105,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fsti(105,4-105,9)
      (Valid
       ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fsti(105,4-105,9)
       (PulseCore.Heap2.disjoint @u2 @x3 @x4))
      ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fsti(105,4-105,9)
      (Valid
       ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fsti(105,4-105,9)
       (PulseCore.Heap2.disjoint @u2 @x5 (PulseCore.Heap2.join @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))
  :named refinement_interpretation_Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))
; haseq for Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(107,6-108,30); use=PulseCore.Heap2.fsti(105,4-105,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))
  :named haseqTm_refine_3cc59cd8c7ca21ae6f21d570fad8321c))

; Encoding query formula : forall (h0: PulseCore.Heap2.heap)
;   (h1: PulseCore.Heap2.heap)
;   (h2: PulseCore.Heap2.heap)
;   (_:
;   Prims.squash (PulseCore.Heap2.disjoint h1 h2 /\
;       PulseCore.Heap2.disjoint h0 (PulseCore.Heap2.join h1 h2))).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.disjoint h0 h1 /\ PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h1) h2 ==>
;   PulseCore.Heap2.disjoint h1 h2 /\
;   (forall (any_result: PulseCore.Heap2.heap).
;       h2 == any_result ==>
;       (forall (any_result: PulseCore.Heap2.heap).
;           PulseCore.Heap2.join h1 h2 == any_result ==>
;           PulseCore.Heap2.disjoint h0 (PulseCore.Heap2.join h1 h2) /\
;           (forall (return_val: h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint h0 h1}).
;               return_val == PulseCore.Heap2.join h1 h2 ==>
;               PulseCore.Heap2.join h1 h2 == return_val ==>
;               (forall (any_result: PulseCore.Heap2.heap).
;                   PulseCore.Heap2.join h0 (PulseCore.Heap2.join h1 h2) == any_result ==>
;                   PulseCore.Heap2.disjoint h0 h1 /\
;                   (forall (any_result: PulseCore.Heap2.heap).
;                       h1 == any_result ==>
;                       (forall (any_result: PulseCore.Heap2.heap).
;                           PulseCore.Heap2.join h0 h1 == any_result ==>
;                           PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h1) h2))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Heap2.join_associative’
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
   ;; def=PulseCore.Heap2.fsti(104,0-112,53); use=PulseCore.Heap2.fsti(104,0-112,53)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (PulseCore.Heap2.heap uu___109))
       (HasType @x1 (PulseCore.Heap2.heap uu___109))
       (HasType @x2 (PulseCore.Heap2.heap uu___109))
       (HasType @x3 (Tm_refine_3cc59cd8c7ca21ae6f21d570fad8321c uu___109 @x1 @x2 @x0))
       ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fsti(110,7-110,21)
       (Valid
        ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fsti(110,7-110,21)
        (PulseCore.Heap2.disjoint uu___109 @x0 @x1))
       ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fsti(111,7-111,31)
       (Valid
        ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fsti(111,7-111,31)
        (PulseCore.Heap2.disjoint uu___109 (PulseCore.Heap2.join uu___109 @x0 @x1) @x2)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(110,6-112,52)
      (and
       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,24-112,26)
       (or
        label_1
        ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,24-112,26)
        (Valid
         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,24-112,26)
         (PulseCore.Heap2.disjoint uu___109 @x1 @x2)))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(110,6-112,52)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (PulseCore.Heap2.heap uu___109))
           ;; def=PulseCore.Heap2.fsti(83,24-104,30); use=PulseCore.Heap2.fsti(110,6-112,52)
           (= @x2 @x4))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(110,6-112,52)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (PulseCore.Heap2.heap uu___109))
              ;; def=PulseCore.Heap2.fsti(83,23-112,27); use=PulseCore.Heap2.fsti(112,7-112,27)
              (= (PulseCore.Heap2.join uu___109 @x1 @x2) @x5))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(110,6-112,52)
             (and
              ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,15-112,27)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,15-112,27)
               (Valid
                ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,15-112,27)
                (PulseCore.Heap2.disjoint uu___109 @x0 (PulseCore.Heap2.join uu___109 @x1 @x2))))
              ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap2.fsti(110,6-112,52)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c uu___109 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap2.fsti(110,6-112,52)
                  (= @x6 (PulseCore.Heap2.join uu___109 @x1 @x2))
                  ;; def=PulseCore.Heap2.fsti(83,24-112,27); use=PulseCore.Heap2.fsti(110,6-112,52)
                  (= (PulseCore.Heap2.join uu___109 @x1 @x2) @x6))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(110,6-112,52)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (PulseCore.Heap2.heap uu___109))
                     ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap2.fsti(110,6-112,52)
                     (=
                      (PulseCore.Heap2.join uu___109 @x0 (PulseCore.Heap2.join uu___109 @x1 @x2))
                      @x7))
                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(110,6-112,52)
                    (and
                     ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,45-112,47)
                     (or
                      label_3
                      ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,45-112,47)
                      (Valid
                       ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,45-112,47)
                       (PulseCore.Heap2.disjoint uu___109 @x0 @x1)))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(110,6-112,52)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 (PulseCore.Heap2.heap uu___109))
                         ;; def=PulseCore.Heap2.fsti(83,24-104,27); use=PulseCore.Heap2.fsti(110,6-112,52)
                         (= @x1 @x8))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(110,6-112,52)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (PulseCore.Heap2.heap uu___109))
                            ;; def=PulseCore.Heap2.fsti(83,10-112,48); use=PulseCore.Heap2.fsti(110,6-112,52)
                            (= (PulseCore.Heap2.join uu___109 @x0 @x1) @x9))
                           ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,49-112,51)
                           (or
                            label_4
                            ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,49-112,51)
                            (Valid
                             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(112,49-112,51)
                             (PulseCore.Heap2.disjoint
                              uu___109
                              (PulseCore.Heap2.join uu___109 @x0 @x1)
                              @x2))))
                          :qid @query.6)))
                       :qid @query.5))))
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

; QUERY ID: (PulseCore.Heap2.join_associative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___109 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h0: PulseCore.Heap2.heap) (h1: PulseCore.Heap2.heap) (h2: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap2.disjoint h1 h2 /\ PulseCore.Heap2.disjoint h0 (PulseCore.Heap2.join h1 h2) /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.disjoint h0 h1 /\ PulseCore.Heap2.disjoint (PulseCore.Heap2.join h0 h1) h2 /\
;         PulseCore.Heap2.join h0 (PulseCore.Heap2.join h1 h2) ==
;         PulseCore.Heap2.join (PulseCore.Heap2.join h0 h1) h2 ==>
;         p pure_result) ==>
;     PulseCore.Heap.disjoint h1.concrete h2.concrete /\
;     PulseCore.Heap.disjoint h0.concrete (PulseCore.Heap.join h1.concrete h2.concrete) /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap.disjoint h0.concrete h1.concrete /\
;         PulseCore.Heap.disjoint (PulseCore.Heap.join h0.concrete h1.concrete) h2.concrete /\
;         PulseCore.Heap.join h0.concrete (PulseCore.Heap.join h1.concrete h2.concrete) ==
;         PulseCore.Heap.join (PulseCore.Heap.join h0.concrete h1.concrete) h2.concrete ==>
;         (forall (any_result: PulseCore.Heap.heap).
;             h0.ghost == any_result ==>
;             (forall (any_result: PulseCore.Heap.heap).
;                 h1.ghost == any_result ==>
;                 (forall (any_result: PulseCore.Heap.heap).
;                     h2.ghost == any_result ==>
;                     PulseCore.Heap.disjoint h1.ghost h2.ghost /\
;                     PulseCore.Heap.disjoint h0.ghost (PulseCore.Heap.join h1.ghost h2.ghost) /\
;                     (forall (pure_result: Prims.unit).
;                         PulseCore.Heap.disjoint h0.ghost h1.ghost /\
;                         PulseCore.Heap.disjoint (PulseCore.Heap.join h0.ghost h1.ghost) h2.ghost /\
;                         PulseCore.Heap.join h0.ghost (PulseCore.Heap.join h1.ghost h2.ghost) ==
;                         PulseCore.Heap.join (PulseCore.Heap.join h0.ghost h1.ghost) h2.ghost ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_associative’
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
       (HasType @x0 (PulseCore.Heap2.heap uu___109))
       (HasType @x1 (PulseCore.Heap2.heap uu___109))
       (HasType @x2 (PulseCore.Heap2.heap uu___109)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fst(59,2-60,47)
          (Valid
           ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fst(59,2-60,47)
           (PulseCore.Heap2.disjoint uu___109 @x1 @x2))
          ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fst(59,2-60,47)
          (Valid
           ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fst(59,2-60,47)
           (PulseCore.Heap2.disjoint uu___109 @x0 (PulseCore.Heap2.join uu___109 @x1 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(59,2-60,47)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fst(59,2-60,47)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fst(59,2-60,47)
               (Valid
                ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fst(59,2-60,47)
                (PulseCore.Heap2.disjoint uu___109 @x0 @x1)))
              ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fst(59,2-60,47)
              (or
               label_3
               ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fst(59,2-60,47)
               (Valid
                ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fst(59,2-60,47)
                (PulseCore.Heap2.disjoint uu___109 (PulseCore.Heap2.join uu___109 @x0 @x1) @x2)))
              ;; def=PulseCore.Heap2.fsti(112,7-112,51); use=PulseCore.Heap2.fst(59,2-60,47)
              (or
               label_4
               ;; def=PulseCore.Heap2.fsti(112,7-112,51); use=PulseCore.Heap2.fst(59,2-60,47)
               (=
                (PulseCore.Heap2.join uu___109 @x0 (PulseCore.Heap2.join uu___109 @x1 @x2))
                (PulseCore.Heap2.join uu___109 (PulseCore.Heap2.join uu___109 @x0 @x1) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(59,2-60,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(59,2-60,47)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(59,2-60,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(59,2-60,47)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(59,4-59,20)
         (and
          ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(59,4-59,20)
          (or
           label_5
           ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(59,4-59,20)
           (Valid
            ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(59,4-59,20)
            (PulseCore.Heap.disjoint
             uu___109
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1)
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x2))))
          ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(59,4-59,20)
          (or
           label_6
           ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(59,4-59,20)
           (Valid
            ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(59,4-59,20)
            (PulseCore.Heap.disjoint
             uu___109
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x0)
             (PulseCore.Heap.join
              uu___109
              (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1)
              (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x2)))))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(59,4-59,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=PulseCore.Heap.fsti(126,7-126,21); use=PulseCore.Heap2.fst(59,4-59,20)
              (Valid
               ;; def=PulseCore.Heap.fsti(126,7-126,21); use=PulseCore.Heap2.fst(59,4-59,20)
               (PulseCore.Heap.disjoint
                uu___109
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x0)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1)))
              ;; def=PulseCore.Heap.fsti(127,7-127,31); use=PulseCore.Heap2.fst(59,4-59,20)
              (Valid
               ;; def=PulseCore.Heap.fsti(127,7-127,31); use=PulseCore.Heap2.fst(59,4-59,20)
               (PulseCore.Heap.disjoint
                uu___109
                (PulseCore.Heap.join
                 uu___109
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x0)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1))
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x2)))
              ;; def=PulseCore.Heap.fsti(128,7-128,51); use=PulseCore.Heap2.fst(59,4-59,20)
              (=
               (PulseCore.Heap.join
                uu___109
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x0)
                (PulseCore.Heap.join
                 uu___109
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x2)))
               (PulseCore.Heap.join
                uu___109
                (PulseCore.Heap.join
                 uu___109
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x0)
                 (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x1))
                (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___109 @x2))))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(59,2-60,47)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (PulseCore.Heap.heap uu___109))
                 ;; def=PulseCore.Heap.fsti(120,22-120,24); use=PulseCore.Heap2.fst(59,2-60,47)
                 (=
                  (FStar.Ghost.reveal
                   (U_succ uu___109)
                   (PulseCore.Heap.heap uu___109)
                   (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                  @x5))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(59,2-60,47)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (PulseCore.Heap.heap uu___109))
                    ;; def=PulseCore.Heap.fsti(120,25-120,27); use=PulseCore.Heap2.fst(59,2-60,47)
                    (=
                     (FStar.Ghost.reveal
                      (U_succ uu___109)
                      (PulseCore.Heap.heap uu___109)
                      (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1))
                     @x6))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(59,2-60,47)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 (PulseCore.Heap.heap uu___109))
                       ;; def=PulseCore.Heap.fsti(120,28-120,30); use=PulseCore.Heap2.fst(59,2-60,47)
                       (=
                        (FStar.Ghost.reveal
                         (U_succ uu___109)
                         (PulseCore.Heap.heap uu___109)
                         (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2))
                        @x7))
                      ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(60,4-60,20)
                      (and
                       ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(60,4-60,20)
                       (or
                        label_7
                        ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(60,4-60,20)
                        (Valid
                         ;; def=PulseCore.Heap.fsti(123,6-123,20); use=PulseCore.Heap2.fst(60,4-60,20)
                         (PulseCore.Heap.disjoint
                          uu___109
                          (FStar.Ghost.reveal
                           (U_succ uu___109)
                           (PulseCore.Heap.heap uu___109)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1))
                          (FStar.Ghost.reveal
                           (U_succ uu___109)
                           (PulseCore.Heap.heap uu___109)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2)))))
                       ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(60,4-60,20)
                       (or
                        label_8
                        ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(60,4-60,20)
                        (Valid
                         ;; def=PulseCore.Heap.fsti(124,6-124,30); use=PulseCore.Heap2.fst(60,4-60,20)
                         (PulseCore.Heap.disjoint
                          uu___109
                          (FStar.Ghost.reveal
                           (U_succ uu___109)
                           (PulseCore.Heap.heap uu___109)
                           (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                          (PulseCore.Heap.join
                           uu___109
                           (FStar.Ghost.reveal
                            (U_succ uu___109)
                            (PulseCore.Heap.heap uu___109)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1))
                           (FStar.Ghost.reveal
                            (U_succ uu___109)
                            (PulseCore.Heap.heap uu___109)
                            (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2))))))
                       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(60,4-60,20)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=PulseCore.Heap.fsti(126,7-126,21); use=PulseCore.Heap2.fst(60,4-60,20)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(126,7-126,21); use=PulseCore.Heap2.fst(60,4-60,20)
                            (PulseCore.Heap.disjoint
                             uu___109
                             (FStar.Ghost.reveal
                              (U_succ uu___109)
                              (PulseCore.Heap.heap uu___109)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                             (FStar.Ghost.reveal
                              (U_succ uu___109)
                              (PulseCore.Heap.heap uu___109)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1))))
                           ;; def=PulseCore.Heap.fsti(127,7-127,31); use=PulseCore.Heap2.fst(60,4-60,20)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(127,7-127,31); use=PulseCore.Heap2.fst(60,4-60,20)
                            (PulseCore.Heap.disjoint
                             uu___109
                             (PulseCore.Heap.join
                              uu___109
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1)))
                             (FStar.Ghost.reveal
                              (U_succ uu___109)
                              (PulseCore.Heap.heap uu___109)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2))))
                           ;; def=PulseCore.Heap.fsti(128,7-128,51); use=PulseCore.Heap2.fst(60,4-60,20)
                           (=
                            (PulseCore.Heap.join
                             uu___109
                             (FStar.Ghost.reveal
                              (U_succ uu___109)
                              (PulseCore.Heap.heap uu___109)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                             (PulseCore.Heap.join
                              uu___109
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1))
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2))))
                            (PulseCore.Heap.join
                             uu___109
                             (PulseCore.Heap.join
                              uu___109
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x0))
                              (FStar.Ghost.reveal
                               (U_succ uu___109)
                               (PulseCore.Heap.heap uu___109)
                               (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x1)))
                             (FStar.Ghost.reveal
                              (U_succ uu___109)
                              (PulseCore.Heap.heap uu___109)
                              (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___109 @x2)))))
                          ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(60,4-60,20)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(60,4-60,20)
                           (ApplyTT @x3 @x8)))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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

; QUERY ID: (PulseCore.Heap2.join_associative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___226 () Universe)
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
(declare-fun Tm_refine_76d0683969564e66db772c9939070587 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(65,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_76d0683969564e66db772c9939070587 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_76d0683969564e66db772c9939070587 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_76d0683969564e66db772c9939070587))
  :named refinement_kinding_Tm_refine_76d0683969564e66db772c9939070587))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(65,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_76d0683969564e66db772c9939070587 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(72,4-74,29)
      (Valid
       ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(72,4-74,29)
       (PulseCore.Heap2.disjoint @u2 @x3 @x4))
      ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
      (Valid
       ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
       (PulseCore.Heap2.disjoint @u2 (PulseCore.Heap2.join @u2 @x3 @x4) @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_76d0683969564e66db772c9939070587 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_76d0683969564e66db772c9939070587))
  :named refinement_interpretation_Tm_refine_76d0683969564e66db772c9939070587))
; haseq for Tm_refine_76d0683969564e66db772c9939070587
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(65,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_76d0683969564e66db772c9939070587 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_76d0683969564e66db772c9939070587 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_76d0683969564e66db772c9939070587))
  :named haseqTm_refine_76d0683969564e66db772c9939070587))

; Encoding query formula : forall (m0: PulseCore.Heap2.heap) (m1: PulseCore.Heap2.heap) (m2: PulseCore.Heap2.heap).
;   (forall (_:
;       Prims.squash (PulseCore.Heap2.disjoint m0 m1 /\
;           PulseCore.Heap2.disjoint (PulseCore.Heap2.join m0 m1) m2)).
;       (* - Could not prove post-condition *)
;       PulseCore.Heap2.disjoint m1 m2 /\ PulseCore.Heap2.disjoint m0 (PulseCore.Heap2.join m1 m2) ==>
;       PulseCore.Heap2.disjoint m1 m2 /\
;       (forall (any_result: PulseCore.Heap2.heap).
;           m2 == any_result ==>
;           (forall (any_result: PulseCore.Heap2.heap).
;               PulseCore.Heap2.join m1 m2 == any_result ==>
;               PulseCore.Heap2.disjoint m0 (PulseCore.Heap2.join m1 m2) /\
;               (forall (return_val: h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint m0 h1}).
;                   return_val == PulseCore.Heap2.join m1 m2 ==>
;                   PulseCore.Heap2.join m1 m2 == return_val ==>
;                   (forall (any_result: PulseCore.Heap2.heap).
;                       PulseCore.Heap2.join m0 (PulseCore.Heap2.join m1 m2) == any_result ==>
;                       PulseCore.Heap2.disjoint m0 m1 /\
;                       (forall (any_result: PulseCore.Heap2.heap).
;                           m1 == any_result ==>
;                           (forall (any_result: PulseCore.Heap2.heap).
;                               PulseCore.Heap2.join m0 m1 == any_result ==>
;                               PulseCore.Heap2.disjoint (PulseCore.Heap2.join m0 m1) m2))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       PulseCore.Heap2.disjoint m0 m1 /\ PulseCore.Heap2.disjoint (PulseCore.Heap2.join m0 m1) m2 /\
;       (forall (pure_result: Prims.unit).
;           PulseCore.Heap2.disjoint m1 m2 /\ PulseCore.Heap2.disjoint m0 (PulseCore.Heap2.join m1 m2) /\
;           PulseCore.Heap2.join m0 (PulseCore.Heap2.join m1 m2) ==
;           PulseCore.Heap2.join (PulseCore.Heap2.join m0 m1) m2 ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (PulseCore.Heap2.disjoint m0 m1 /\
;             PulseCore.Heap2.disjoint m2 (PulseCore.Heap2.join m0 m1) ==>
;             PulseCore.Heap2.disjoint m2 m0 /\ PulseCore.Heap2.disjoint m2 m1 /\
;             PulseCore.Heap2.disjoint (PulseCore.Heap2.join m2 m0) m1 /\
;             PulseCore.Heap2.disjoint (PulseCore.Heap2.join m2 m1) m0) ==>
;           PulseCore.Heap2.disjoint m2 m1 /\
;           (forall (pure_result: Prims.unit).
;               PulseCore.Heap2.disjoint m1 m2 /\
;               PulseCore.Heap2.join m2 m1 == PulseCore.Heap2.join m1 m2 ==>
;               PulseCore.Heap2.disjoint m1 m2 /\
;               PulseCore.Heap2.disjoint m0 (PulseCore.Heap2.join m1 m2) /\
;               (forall (pure_result: Prims.unit).
;                   PulseCore.Heap2.disjoint m0 m1 /\
;                   PulseCore.Heap2.disjoint (PulseCore.Heap2.join m0 m1) m2 /\
;                   PulseCore.Heap2.join m0 (PulseCore.Heap2.join m1 m2) ==
;                   PulseCore.Heap2.join (PulseCore.Heap2.join m0 m1) m2 ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_associative2’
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
       (HasType @x0 (PulseCore.Heap2.heap uu___226))
       (HasType @x1 (PulseCore.Heap2.heap uu___226))
       (HasType @x2 (PulseCore.Heap2.heap uu___226)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.Heap2.fst(72,4-74,29); use=PulseCore.Heap2.fst(72,4-74,29)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_76d0683969564e66db772c9939070587 uu___226 @x0 @x1 @x2))
           ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(72,4-74,29)
           (Valid
            ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(72,4-74,29)
            (PulseCore.Heap2.disjoint uu___226 @x1 @x2))
           ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(72,4-74,29)
           (Valid
            ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(72,4-74,29)
            (PulseCore.Heap2.disjoint uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(72,4-74,29)
          (and
           ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(70,23-70,25)
           (or
            label_1
            ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
            (Valid
             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
             (PulseCore.Heap2.disjoint uu___226 @x1 @x2)))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(72,4-74,29)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (PulseCore.Heap2.heap uu___226))
               ;; def=PulseCore.Heap2.fsti(83,24-83,26); use=PulseCore.Heap2.fst(72,4-74,29)
               (= @x2 @x4))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(72,4-74,29)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (PulseCore.Heap2.heap uu___226))
                  ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fst(72,4-74,29)
                  (= (PulseCore.Heap2.join uu___226 @x1 @x2) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(72,4-74,29)
                 (and
                  ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(70,14-70,26)
                  (or
                   label_2
                   ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                    (PulseCore.Heap2.disjoint uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))))
                  ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap2.fst(72,4-74,29)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c uu___226 @x0))
                      ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap2.fst(72,4-74,29)
                      (= @x6 (PulseCore.Heap2.join uu___226 @x1 @x2))
                      ;; def=PulseCore.Heap2.fsti(83,24-83,26); use=PulseCore.Heap2.fst(72,4-74,29)
                      (= (PulseCore.Heap2.join uu___226 @x1 @x2) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(72,4-74,29)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (PulseCore.Heap2.heap uu___226))
                         ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap2.fst(72,4-74,29)
                         (=
                          (PulseCore.Heap2.join uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))
                          @x7))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(72,4-74,29)
                        (and
                         ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(70,44-70,46)
                         (or
                          label_3
                          ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                          (Valid
                           ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                           (PulseCore.Heap2.disjoint uu___226 @x0 @x1)))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(72,4-74,29)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (PulseCore.Heap2.heap uu___226))
                             ;; def=PulseCore.Heap2.fsti(83,24-83,26); use=PulseCore.Heap2.fst(72,4-74,29)
                             (= @x1 @x8))
                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(72,4-74,29)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 (PulseCore.Heap2.heap uu___226))
                                ;; def=PulseCore.Heap2.fsti(83,10-83,12); use=PulseCore.Heap2.fst(72,4-74,29)
                                (= (PulseCore.Heap2.join uu___226 @x0 @x1) @x9))
                               ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(70,48-70,50)
                               (or
                                label_4
                                ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                                (Valid
                                 ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fst(72,4-74,29)
                                 (PulseCore.Heap2.disjoint
                                  uu___226
                                  (PulseCore.Heap2.join uu___226 @x0 @x1)
                                  @x2))))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(72,4-74,29)
           (Valid
            ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(72,4-74,29)
            (PulseCore.Heap2.disjoint uu___226 @x0 @x1))
           ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
           (Valid
            ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(72,4-74,29)
            (PulseCore.Heap2.disjoint uu___226 (PulseCore.Heap2.join uu___226 @x0 @x1) @x2))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(72,4-74,29)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_5 (HasType @x4 Prims.unit))
               ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(72,4-74,29)
               (or
                label_6
                ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(72,4-74,29)
                (Valid
                 ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(72,4-74,29)
                 (PulseCore.Heap2.disjoint uu___226 @x1 @x2)))
               ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(72,4-74,29)
               (or
                label_7
                ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(72,4-74,29)
                (Valid
                 ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(72,4-74,29)
                 (PulseCore.Heap2.disjoint uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))))
               ;; def=PulseCore.Heap2.fst(70,6-70,50); use=PulseCore.Heap2.fst(72,4-74,29)
               (or
                label_8
                ;; def=PulseCore.Heap2.fst(70,6-70,50); use=PulseCore.Heap2.fst(72,4-74,29)
                (=
                 (PulseCore.Heap2.join uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))
                 (PulseCore.Heap2.join uu___226 (PulseCore.Heap2.join uu___226 @x0 @x1) @x2))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(72,4-74,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(72,4-74,29)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(72,4-74,29)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(72,4-74,29)
                (ApplyTT @x3 @x4)))
             :qid @query.9)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(72,4-72,17)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=PulseCore.Heap2.fsti(96,10-101,36); use=PulseCore.Heap2.fst(72,4-72,17)
              (implies
               ;; def=PulseCore.Heap2.fsti(96,11-97,35); use=PulseCore.Heap2.fst(72,4-72,17)
               (and
                ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(96,11-96,25); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 @x0 @x1))
                ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(97,11-97,35); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 @x2 (PulseCore.Heap2.join uu___226 @x0 @x1))))
               ;; def=PulseCore.Heap2.fsti(98,11-101,35); use=PulseCore.Heap2.fst(72,4-72,17)
               (and
                ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(98,11-98,25); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 @x2 @x0))
                ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(99,11-99,25); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 @x2 @x1))
                ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(100,11-100,35); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 (PulseCore.Heap2.join uu___226 @x2 @x0) @x1))
                ;; def=PulseCore.Heap2.fsti(101,11-101,35); use=PulseCore.Heap2.fst(72,4-72,17)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(101,11-101,35); use=PulseCore.Heap2.fst(72,4-72,17)
                 (PulseCore.Heap2.disjoint uu___226 (PulseCore.Heap2.join uu___226 @x2 @x1) @x0)))))
             ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(73,4-73,20)
             (and
              ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.Heap2.fst(73,4-73,20)
              (or
               label_9
               ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.Heap2.fst(73,4-73,20)
               (Valid
                ;; def=PulseCore.Heap2.fsti(89,6-89,20); use=PulseCore.Heap2.fst(73,4-73,20)
                (PulseCore.Heap2.disjoint uu___226 @x2 @x1)))
              ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(73,4-73,20)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fst(73,4-73,20)
                  (Valid
                   ;; def=PulseCore.Heap2.fsti(91,7-91,21); use=PulseCore.Heap2.fst(73,4-73,20)
                   (PulseCore.Heap2.disjoint uu___226 @x1 @x2))
                  ;; def=PulseCore.Heap2.fsti(92,7-92,31); use=PulseCore.Heap2.fst(73,4-73,20)
                  (= (PulseCore.Heap2.join uu___226 @x2 @x1) (PulseCore.Heap2.join uu___226 @x1 @x2)))
                 ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(74,4-74,20)
                 (and
                  ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fst(74,4-74,20)
                  (or
                   label_10
                   ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fst(74,4-74,20)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.Heap2.fst(74,4-74,20)
                    (PulseCore.Heap2.disjoint uu___226 @x1 @x2)))
                  ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fst(74,4-74,20)
                  (or
                   label_11
                   ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fst(74,4-74,20)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.Heap2.fst(74,4-74,20)
                    (PulseCore.Heap2.disjoint uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(74,4-74,20)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fst(74,4-74,20)
                      (Valid
                       ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.Heap2.fst(74,4-74,20)
                       (PulseCore.Heap2.disjoint uu___226 @x0 @x1))
                      ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fst(74,4-74,20)
                      (Valid
                       ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.Heap2.fst(74,4-74,20)
                       (PulseCore.Heap2.disjoint
                        uu___226
                        (PulseCore.Heap2.join uu___226 @x0 @x1)
                        @x2))
                      ;; def=PulseCore.Heap2.fsti(112,7-112,51); use=PulseCore.Heap2.fst(74,4-74,20)
                      (=
                       (PulseCore.Heap2.join uu___226 @x0 (PulseCore.Heap2.join uu___226 @x1 @x2))
                       (PulseCore.Heap2.join uu___226 (PulseCore.Heap2.join uu___226 @x0 @x1) @x2)))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(74,4-74,20)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(74,4-74,20)
                      (ApplyTT @x3 @x6)))
                    :qid @query.12))))
                :qid @query.11))))
            :qid @query.10)))
         :qid @query.8))))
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

; QUERY ID: (PulseCore.Heap2.join_associative2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.empty_heap (Universe) Term)
(declare-fun PulseCore.Heap2.empty_heap (Universe) Term)
; Equation for PulseCore.Heap2.empty_heap
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(18,4-18,14); use=PulseCore.Heap2.fst(18,4-18,14)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.Heap2.empty_heap @u0)
     (PulseCore.Heap2.Mkheap
      @u0
      (PulseCore.Heap.empty_heap @u0)
      (FStar.Ghost.hide (U_succ @u0) (PulseCore.Heap.heap @u0) (PulseCore.Heap.empty_heap @u0))))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid equation_PulseCore.Heap2.empty_heap))
  :named equation_PulseCore.Heap2.empty_heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.empty_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(55,4-55,14); use=PulseCore.Heap.fsti(55,4-55,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.empty_heap @u0) (PulseCore.Heap.heap @u0))
    :pattern ((PulseCore.Heap.empty_heap @u0))
    :qid function_token_typing_PulseCore.Heap.empty_heap))
  :named function_token_typing_PulseCore.Heap.empty_heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(18,4-18,14); use=PulseCore.Heap2.fst(18,4-18,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid function_token_typing_PulseCore.Heap2.empty_heap))
  :named function_token_typing_PulseCore.Heap2.empty_heap))
; Lemma: PulseCore.Heap2.h_join_empty
;;; Fact-ids: Name PulseCore.Heap2.h_join_empty; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.heap @u0))
     ;; def=PulseCore.Heap2.fst(77,10-78,38); use=PulseCore.Heap2.fst(77,10-78,38)
     (and
      ;; def=PulseCore.Heap2.fst(77,11-77,36); use=PulseCore.Heap2.fst(77,11-77,36)
      (Valid
       ;; def=PulseCore.Heap2.fst(77,11-77,36); use=PulseCore.Heap2.fst(77,11-77,36)
       (PulseCore.Heap.disjoint @u0 @x1 (PulseCore.Heap.empty_heap @u0)))
      ;; def=PulseCore.Heap2.fst(78,11-78,37); use=PulseCore.Heap2.fst(78,11-78,37)
      (= (PulseCore.Heap.join @u0 @x1 (PulseCore.Heap.empty_heap @u0)) @x1)))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 (PulseCore.Heap.empty_heap @u0)))
    :pattern ((PulseCore.Heap.join @u0 @x1 (PulseCore.Heap.empty_heap @u0)))
    :qid lemma_PulseCore.Heap2.h_join_empty))
  :named lemma_PulseCore.Heap2.h_join_empty))
; Lemma: PulseCore.Heap2.join_associative2
;;; Fact-ids: Name PulseCore.Heap2.join_associative2; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (PulseCore.Heap2.heap @u0))
      (HasType @x3 (PulseCore.Heap2.heap @u0))
      ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(65,6-65,20)
      (Valid
       ;; def=PulseCore.Heap2.fst(65,6-65,20); use=PulseCore.Heap2.fst(65,6-65,20)
       (PulseCore.Heap2.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(66,6-66,30)
      (Valid
       ;; def=PulseCore.Heap2.fst(66,6-66,30); use=PulseCore.Heap2.fst(66,6-66,30)
       (PulseCore.Heap2.disjoint @u0 (PulseCore.Heap2.join @u0 @x1 @x2) @x3)))
     ;; def=PulseCore.Heap2.fst(68,6-70,50); use=PulseCore.Heap2.fst(68,6-70,50)
     (and
      ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(68,6-68,20)
      (Valid
       ;; def=PulseCore.Heap2.fst(68,6-68,20); use=PulseCore.Heap2.fst(68,6-68,20)
       (PulseCore.Heap2.disjoint @u0 @x2 @x3))
      ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(69,6-69,30)
      (Valid
       ;; def=PulseCore.Heap2.fst(69,6-69,30); use=PulseCore.Heap2.fst(69,6-69,30)
       (PulseCore.Heap2.disjoint @u0 @x1 (PulseCore.Heap2.join @u0 @x2 @x3)))
      ;; def=PulseCore.Heap2.fst(70,6-70,50); use=PulseCore.Heap2.fst(70,6-70,50)
      (=
       (PulseCore.Heap2.join @u0 @x1 (PulseCore.Heap2.join @u0 @x2 @x3))
       (PulseCore.Heap2.join @u0 (PulseCore.Heap2.join @u0 @x1 @x2) @x3))))
    :pattern ((PulseCore.Heap2.join @u0 (PulseCore.Heap2.join @u0 @x1 @x2) @x3))
    :qid lemma_PulseCore.Heap2.join_associative2))
  :named lemma_PulseCore.Heap2.join_associative2))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.empty_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(55,4-55,14); use=PulseCore.Heap.fsti(55,4-55,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.empty_heap @u0) (PulseCore.Heap.heap @u0))
    :pattern ((PulseCore.Heap.empty_heap @u0))
    :qid typing_PulseCore.Heap.empty_heap))
  :named typing_PulseCore.Heap.empty_heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(18,4-18,14); use=PulseCore.Heap2.fst(18,4-18,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid typing_PulseCore.Heap2.empty_heap))
  :named typing_PulseCore.Heap2.empty_heap))
(push) ;; push{1
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.disjoint h PulseCore.Heap2.empty_heap /\
;         PulseCore.Heap2.join h PulseCore.Heap2.empty_heap == h ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_empty’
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
      (HasType @x0 (PulseCore.Heap2.heap uu___53))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(84,19-84,21)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.Heap2.fst(84,19-84,21)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.Heap2.fst(84,19-84,21)
               (Valid
                ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.Heap2.fst(84,19-84,21)
                (PulseCore.Heap2.disjoint uu___53 @x0 (PulseCore.Heap2.empty_heap uu___53))))
              ;; def=PulseCore.Heap2.fsti(116,11-116,33); use=PulseCore.Heap2.fst(84,19-84,21)
              (or
               label_3
               ;; def=PulseCore.Heap2.fsti(116,11-116,33); use=PulseCore.Heap2.fst(84,19-84,21)
               (= (PulseCore.Heap2.join uu___53 @x0 (PulseCore.Heap2.empty_heap uu___53)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(84,19-84,21)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(84,19-84,21)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(84,19-84,21)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(84,19-84,21)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.join_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m0: PulseCore.Heap2.heap) (m1: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap2.disjoint m0 m1 /\ PulseCore.Heap2.join m0 m1 == PulseCore.Heap2.empty_heap /\
;     (forall (pure_result: Prims.unit).
;         m0 == PulseCore.Heap2.empty_heap /\ m1 == PulseCore.Heap2.empty_heap ==> p pure_result) ==>
;     PulseCore.Heap.disjoint m0.concrete m1.concrete /\
;     PulseCore.Heap.join m0.concrete m1.concrete == PulseCore.Heap.empty_heap /\
;     (forall (pure_result: Prims.unit).
;         m0.concrete == PulseCore.Heap.empty_heap /\ m1.concrete == PulseCore.Heap.empty_heap ==>
;         (forall (any_result: PulseCore.Heap.heap).
;             m0.ghost == any_result ==>
;             (forall (any_result: PulseCore.Heap.heap).
;                 m1.ghost == any_result ==>
;                 PulseCore.Heap.disjoint m0.ghost m1.ghost /\
;                 PulseCore.Heap.join m0.ghost m1.ghost == PulseCore.Heap.empty_heap /\
;                 (forall (pure_result: Prims.unit).
;                     m0.ghost == PulseCore.Heap.empty_heap /\ m1.ghost == PulseCore.Heap.empty_heap ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join_empty_inverse’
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
      (and (HasType @x0 (PulseCore.Heap2.heap uu___72)) (HasType @x1 (PulseCore.Heap2.heap uu___72)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap2.fst(88,12-88,26); use=PulseCore.Heap2.fst(90,2-91,40)
          (Valid
           ;; def=PulseCore.Heap2.fst(88,12-88,26); use=PulseCore.Heap2.fst(90,2-91,40)
           (PulseCore.Heap2.disjoint uu___72 @x0 @x1))
          ;; def=PulseCore.Heap2.fst(88,30-88,54); use=PulseCore.Heap2.fst(90,2-91,40)
          (= (PulseCore.Heap2.join uu___72 @x0 @x1) (PulseCore.Heap2.empty_heap uu___72))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(90,2-91,40)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fst(89,11-89,27); use=PulseCore.Heap2.fst(90,2-91,40)
              (or
               label_2
               ;; def=PulseCore.Heap2.fst(89,11-89,27); use=PulseCore.Heap2.fst(90,2-91,40)
               (= @x0 (PulseCore.Heap2.empty_heap uu___72)))
              ;; def=PulseCore.Heap2.fst(89,31-89,47); use=PulseCore.Heap2.fst(90,2-91,40)
              (or
               label_3
               ;; def=PulseCore.Heap2.fst(89,31-89,47); use=PulseCore.Heap2.fst(90,2-91,40)
               (= @x1 (PulseCore.Heap2.empty_heap uu___72))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(90,2-91,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(90,2-91,40)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(90,2-91,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(90,2-91,40)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(90,4-90,22)
         (and
          ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(90,4-90,22)
          (or
           label_4
           ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(90,4-90,22)
           (Valid
            ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(90,4-90,22)
            (PulseCore.Heap.disjoint
             uu___72
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x0)
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x1))))
          ;; def=PulseCore.Heap.fsti(136,30-136,54); use=PulseCore.Heap2.fst(90,4-90,22)
          (or
           label_5
           ;; def=PulseCore.Heap.fsti(136,30-136,54); use=PulseCore.Heap2.fst(90,4-90,22)
           (=
            (PulseCore.Heap.join
             uu___72
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x0)
             (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x1))
            (PulseCore.Heap.empty_heap uu___72)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(90,4-90,22)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=PulseCore.Heap.fsti(137,11-137,27); use=PulseCore.Heap2.fst(90,4-90,22)
              (=
               (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x0)
               (PulseCore.Heap.empty_heap uu___72))
              ;; def=PulseCore.Heap.fsti(137,31-137,47); use=PulseCore.Heap2.fst(90,4-90,22)
              (=
               (PulseCore.Heap2.__proj__Mkheap__item__concrete uu___72 @x1)
               (PulseCore.Heap.empty_heap uu___72)))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(90,2-91,40)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (PulseCore.Heap.heap uu___72))
                 ;; def=PulseCore.Heap.fsti(134,24-134,26); use=PulseCore.Heap2.fst(90,2-91,40)
                 (=
                  (FStar.Ghost.reveal
                   (U_succ uu___72)
                   (PulseCore.Heap.heap uu___72)
                   (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x0))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(90,2-91,40)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (PulseCore.Heap.heap uu___72))
                    ;; def=PulseCore.Heap.fsti(134,27-134,29); use=PulseCore.Heap2.fst(90,2-91,40)
                    (=
                     (FStar.Ghost.reveal
                      (U_succ uu___72)
                      (PulseCore.Heap.heap uu___72)
                      (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x1))
                     @x5))
                   ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(91,4-91,22)
                   (and
                    ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(91,4-91,22)
                    (or
                     label_6
                     ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(91,4-91,22)
                     (Valid
                      ;; def=PulseCore.Heap.fsti(136,12-136,26); use=PulseCore.Heap2.fst(91,4-91,22)
                      (PulseCore.Heap.disjoint
                       uu___72
                       (FStar.Ghost.reveal
                        (U_succ uu___72)
                        (PulseCore.Heap.heap uu___72)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x0))
                       (FStar.Ghost.reveal
                        (U_succ uu___72)
                        (PulseCore.Heap.heap uu___72)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x1)))))
                    ;; def=PulseCore.Heap.fsti(136,30-136,54); use=PulseCore.Heap2.fst(91,4-91,22)
                    (or
                     label_7
                     ;; def=PulseCore.Heap.fsti(136,30-136,54); use=PulseCore.Heap2.fst(91,4-91,22)
                     (=
                      (PulseCore.Heap.join
                       uu___72
                       (FStar.Ghost.reveal
                        (U_succ uu___72)
                        (PulseCore.Heap.heap uu___72)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x0))
                       (FStar.Ghost.reveal
                        (U_succ uu___72)
                        (PulseCore.Heap.heap uu___72)
                        (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x1)))
                      (PulseCore.Heap.empty_heap uu___72)))
                    ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(91,4-91,22)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=PulseCore.Heap.fsti(137,11-137,27); use=PulseCore.Heap2.fst(91,4-91,22)
                        (=
                         (FStar.Ghost.reveal
                          (U_succ uu___72)
                          (PulseCore.Heap.heap uu___72)
                          (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x0))
                         (PulseCore.Heap.empty_heap uu___72))
                        ;; def=PulseCore.Heap.fsti(137,31-137,47); use=PulseCore.Heap2.fst(91,4-91,22)
                        (=
                         (FStar.Ghost.reveal
                          (U_succ uu___72)
                          (PulseCore.Heap.heap uu___72)
                          (PulseCore.Heap2.__proj__Mkheap__item__ghost uu___72 @x1))
                         (PulseCore.Heap.empty_heap uu___72)))
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(91,4-91,22)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(91,4-91,22)
                        (ApplyTT @x2 @x6)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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

; QUERY ID: (PulseCore.Heap2.join_empty_inverse, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; _: heap -> prop
(declare-fun Tm_arrow_d226326c1fdfbeb041375effaed2be94 (Universe) Term)
; kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
  :named kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u2)))
    :qid PulseCore.Heap2_pre_typing_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
  :named PulseCore.Heap2_pre_typing_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
; interpretation_Tm_arrow_d226326c1fdfbeb041375effaed2be94
;;; Fact-ids: 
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
; Encoding query formula : forall (p: (_: PulseCore.Heap2.heap -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (h0: PulseCore.Heap2.heap).
;     (* - Could not prove post-condition *)
;     forall (h1: PulseCore.Heap2.heap).
;       p h0 /\ PulseCore.Heap2.disjoint h0 h1 ==> PulseCore.Heap2.disjoint h0 h1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let heap_prop_is_affine’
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
      (HasType @x0 (Tm_arrow_d226326c1fdfbeb041375effaed2be94 a))
      ;; def=PulseCore.Heap2.fsti(132,2-132,69); use=PulseCore.Heap2.fsti(132,2-132,69)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (PulseCore.Heap2.heap a))
         ;; def=PulseCore.Heap2.fsti(132,9-132,69); use=PulseCore.Heap2.fsti(132,9-132,69)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (PulseCore.Heap2.heap a))
             ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
             (Valid
              ;; def=PulseCore.Heap2.fsti(132,28-132,32); use=PulseCore.Heap2.fsti(132,28-132,32)
              (ApplyTT @x0 @x1))
             ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
             (Valid
              ;; def=PulseCore.Heap2.fsti(132,36-132,50); use=PulseCore.Heap2.fsti(132,36-132,50)
              (PulseCore.Heap2.disjoint a @x1 @x2)))
            ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(132,66-132,68)
            (or
             label_1
             ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(132,66-132,68)
             (Valid
              ;; def=PulseCore.Heap2.fsti(83,36-83,50); use=PulseCore.Heap2.fsti(132,66-132,68)
              (PulseCore.Heap2.disjoint a @x1 @x2))))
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

; QUERY ID: (PulseCore.Heap2.heap_prop_is_affine, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun PulseCore.Heap2.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap2.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap2.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun Tm_abs_6f14471b97cce6e7146b26934f611058 (Universe Term Term) Term)
(declare-fun Tm_abs_78ec8a5cfd41137617f79c77673ea294 (Universe Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_ba7fc23b028c83906b3048237e03bede (Universe) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: heap -> Type0
(declare-fun Tm_arrow_9166ad3490806690393a1b979aa000ca (Universe) Term)
; _: heap -> prop
(declare-fun Tm_arrow_d226326c1fdfbeb041375effaed2be94 (Universe) Term)
(declare-fun Tm_refine_7645a3b75e20e678bb5c65cd40767eac (Universe) Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_c0e0e119866c24452d4939505da98a46 (Universe) Term)
; interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; interpretation_Tm_arrow_9166ad3490806690393a1b979aa000ca
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,16-93,20); use=PulseCore.Heap2.fst(93,16-93,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9166ad3490806690393a1b979aa000ca @u1))
     (and
      ;; def=PulseCore.Heap2.fst(93,16-93,20); use=PulseCore.Heap2.fst(93,16-93,24)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Heap2.heap @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_9166ad3490806690393a1b979aa000ca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9166ad3490806690393a1b979aa000ca @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_9166ad3490806690393a1b979aa000ca))
  :named PulseCore.Heap2_interpretation_Tm_arrow_9166ad3490806690393a1b979aa000ca))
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
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq))
  :named defn_equation_FStar.FunctionalExtensionality.feq))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq.1)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq))
  :named equation_FStar.FunctionalExtensionality.feq))
; Equation for FStar.FunctionalExtensionality.is_restricted
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted))
  :named equation_FStar.FunctionalExtensionality.is_restricted))
; Equation for FStar.FunctionalExtensionality.restricted_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_t))
  :named equation_FStar.FunctionalExtensionality.restricted_t))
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
; Equation for PulseCore.Heap2.interp
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(94,4-94,10); use=PulseCore.Heap2.fst(94,4-94,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.interp @u0 @x1 @x2) (ApplyTT @x1 @x2))
    :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.interp))
  :named equation_PulseCore.Heap2.interp))
; Equation for PulseCore.Heap2.slprop
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap2.slprop @u0) (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid equation_PulseCore.Heap2.slprop))
  :named equation_PulseCore.Heap2.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid function_token_typing_PulseCore.Heap2.a_heap_prop))
  :named function_token_typing_PulseCore.Heap2.a_heap_prop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid function_token_typing_PulseCore.Heap2.slprop))
  :named function_token_typing_PulseCore.Heap2.slprop))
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
; interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 (ApplyTT @x4 @x0) (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; interpretation_Tm_abs_ba7fc23b028c83906b3048237e03bede
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Heap2.fst(93,21-93,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_ba7fc23b028c83906b3048237e03bede @u1) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_ba7fc23b028c83906b3048237e03bede @u1) @x0))
    :qid interpretation_Tm_abs_ba7fc23b028c83906b3048237e03bede))
  :named interpretation_Tm_abs_ba7fc23b028c83906b3048237e03bede))
; kinding_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_9166ad3490806690393a1b979aa000ca
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,16-93,20); use=PulseCore.Heap2.fst(93,16-93,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_9166ad3490806690393a1b979aa000ca @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_9166ad3490806690393a1b979aa000ca @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_9166ad3490806690393a1b979aa000ca))
  :named kinding_Tm_arrow_9166ad3490806690393a1b979aa000ca))
; kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94
;;; Fact-ids: Name PulseCore.Heap2.heap_prop_is_affine; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(131,27-131,43); use=PulseCore.Heap2.fsti(131,27-131,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
  :named kinding_Tm_arrow_d226326c1fdfbeb041375effaed2be94))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
  :named l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
; Lemma: FStar.FunctionalExtensionality.extensionality
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fsti(133,21-133,72)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
       (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fsti(133,41-133,71)
      (=
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality))
  :named lemma_FStar.FunctionalExtensionality.extensionality))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
      (FStar.FunctionalExtensionality.feq
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fsti(84,12-84,58)
     (=
      (FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
       (FStar.FunctionalExtensionality.is_restricted @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,13-93,56); use=PulseCore.Heap2.fst(93,13-93,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c0e0e119866c24452d4939505da98a46 @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        (U_succ @u2)
        U_zero
        (PulseCore.Heap2.heap @u2)
        (Tm_abs_ba7fc23b028c83906b3048237e03bede @u2)))
      ;; def=PulseCore.Heap2.fst(93,33-93,54); use=PulseCore.Heap2.fst(93,33-93,54)
      (Valid
       ;; def=PulseCore.Heap2.fst(93,33-93,54); use=PulseCore.Heap2.fst(93,33-93,54)
       (PulseCore.Heap2.heap_prop_is_affine @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c0e0e119866c24452d4939505da98a46 @u2)))
    :qid refinement_interpretation_Tm_refine_c0e0e119866c24452d4939505da98a46))
  :named refinement_interpretation_Tm_refine_c0e0e119866c24452d4939505da98a46))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,13-93,56); use=PulseCore.Heap2.fst(93,13-93,56)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0)
     (Tm_type (U_max (U_succ @u0) U_zero)))
    :pattern
     ((HasType
       (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0)
       (Tm_type (U_max (U_succ @u0) U_zero))))
    :qid refinement_kinding_Tm_refine_c0e0e119866c24452d4939505da98a46))
  :named refinement_kinding_Tm_refine_c0e0e119866c24452d4939505da98a46))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq))
  :named typing_FStar.FunctionalExtensionality.feq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted))
  :named typing_FStar.FunctionalExtensionality.is_restricted))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(74,4-74,13); use=FStar.FunctionalExtensionality.fsti(74,4-74,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain))
  :named typing_FStar.FunctionalExtensionality.on_domain))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_t))
  :named typing_FStar.FunctionalExtensionality.restricted_t))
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
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid typing_PulseCore.Heap2.a_heap_prop))
  :named typing_PulseCore.Heap2.a_heap_prop))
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
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.interp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(94,4-94,10); use=PulseCore.Heap2.fst(94,4-94,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.interp @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap2.interp @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.interp))
  :named typing_PulseCore.Heap2.interp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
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
; typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; typing_Tm_abs_ba7fc23b028c83906b3048237e03bede
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Heap2.fst(93,21-93,24)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_ba7fc23b028c83906b3048237e03bede @u0)
     (Tm_arrow_9166ad3490806690393a1b979aa000ca @u0))
    :pattern ((Tm_abs_ba7fc23b028c83906b3048237e03bede @u0))
    :qid typing_Tm_abs_ba7fc23b028c83906b3048237e03bede))
  :named typing_Tm_abs_ba7fc23b028c83906b3048237e03bede))
(push) ;; push{1
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (f: PulseCore.Heap2.a_heap_prop).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.heap_prop_is_affine (FStar.FunctionalExtensionality.on_domain PulseCore.Heap2.heap
;         f) /\
;   (forall (h: PulseCore.Heap2.heap).
;       PulseCore.Heap2.interp (FStar.FunctionalExtensionality.on_domain PulseCore.Heap2.heap f) h <==>
;       f h)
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
      (HasType @x0 (PulseCore.Heap2.a_heap_prop uu___26))
      ;; def=PulseCore.Heap2.fsti(156,41-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
      (and
       ;; def=PulseCore.Heap2.fst(93,33-93,54); use=PulseCore.Heap2.fst(95,18-95,26)
       (or
        label_1
        ;; def=PulseCore.Heap2.fst(93,33-93,54); use=PulseCore.Heap2.fst(95,18-95,26)
        (Valid
         ;; def=PulseCore.Heap2.fst(93,33-93,54); use=PulseCore.Heap2.fst(95,18-95,26)
         (PulseCore.Heap2.heap_prop_is_affine
          uu___26
          (FStar.FunctionalExtensionality.on_domain
           (U_succ uu___26)
           U_zero
           (PulseCore.Heap2.heap uu___26)
           (Tm_abs_ba7fc23b028c83906b3048237e03bede uu___26)
           @x0))))
       ;; def=PulseCore.Heap2.fsti(156,41-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (PulseCore.Heap2.heap uu___26))
          ;; def=PulseCore.Heap2.fsti(156,50-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
          (or
           label_2
           ;; def=PulseCore.Heap2.fsti(156,50-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
           (iff
            ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fst(95,18-95,26)
            (Valid
             ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fst(95,18-95,26)
             (PulseCore.Heap2.interp
              uu___26
              (FStar.FunctionalExtensionality.on_domain
               (U_succ uu___26)
               U_zero
               (PulseCore.Heap2.heap uu___26)
               (Tm_abs_ba7fc23b028c83906b3048237e03bede uu___26)
               @x0)
              @x1))
            ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
            (Valid
             ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fst(95,18-95,26)
             (ApplyTT @x0 @x1)))))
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

; QUERY ID: (PulseCore.Heap2.as_slprop, 1)
; STATUS: unsat
