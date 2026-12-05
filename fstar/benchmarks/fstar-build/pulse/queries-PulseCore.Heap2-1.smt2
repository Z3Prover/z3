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

(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PredicateExtensionality.peq (Universe Term Term Term) Term)
(declare-fun FStar.PredicateExtensionality.predicate (Universe Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.Heap.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap.heap (Universe) Term)
(declare-fun PulseCore.Heap.join (Universe Term Term) Term)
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
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.equiv (Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap2.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun Tm_abs_330d8b9e4936657fd26002b3c12dde4a (Universe Term Term) Term)
(declare-fun Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 (Term Universe Term Term) Term)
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
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_8e674d733943b7a0a4e1fd1da53454ca (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_c0e0e119866c24452d4939505da98a46 (Universe) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for FStar.PredicateExtensionality.peq
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.PredicateExtensionality.peq))
  :named defn_equation_FStar.PredicateExtensionality.peq))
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
; Equation for FStar.PredicateExtensionality.peq
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
     ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.PredicateExtensionality.fst(23,12-23,28); use=FStar.PredicateExtensionality.fst(23,12-23,28)
        (iff
         ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
          (ApplyTT @x2 @x4))
         ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
          (ApplyTT @x3 @x4))))
       :qid equation_FStar.PredicateExtensionality.peq.1)))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid equation_FStar.PredicateExtensionality.peq))
  :named equation_FStar.PredicateExtensionality.peq))
; Equation for FStar.PredicateExtensionality.predicate
;;; Fact-ids: Name FStar.PredicateExtensionality.predicate; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(20,4-20,13); use=FStar.PredicateExtensionality.fst(20,4-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.PredicateExtensionality.predicate @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((FStar.PredicateExtensionality.predicate @u0 @x1))
    :qid equation_FStar.PredicateExtensionality.predicate))
  :named equation_FStar.PredicateExtensionality.predicate))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; Equation for PulseCore.Heap2.slprop
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap2.slprop @u0) (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid equation_PulseCore.Heap2.slprop))
  :named equation_PulseCore.Heap2.slprop))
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
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid function_token_typing_PulseCore.Heap.heap))
  :named function_token_typing_PulseCore.Heap.heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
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
; haseq for Tm_refine_a94de11175d00fdbbdf07b37c09f231c
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
; haseq for Tm_refine_c0e0e119866c24452d4939505da98a46
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,13-93,56); use=PulseCore.Heap2.fst(93,13-93,56)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.hasEq (U_max (U_succ @u0) U_zero) (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ @u0) U_zero)
       (FStar.FunctionalExtensionality.restricted_t
        (U_succ @u0)
        U_zero
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_ba7fc23b028c83906b3048237e03bede @u0)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max (U_succ @u0) U_zero) (Tm_refine_c0e0e119866c24452d4939505da98a46 @u0))))
    :qid haseqTm_refine_c0e0e119866c24452d4939505da98a46))
  :named haseqTm_refine_c0e0e119866c24452d4939505da98a46))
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
; interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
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
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2; Name PulseCore.Heap2.Mkheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(9,5-9,9); use=PulseCore.Heap2.fst(9,5-9,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid kinding_PulseCore.Heap2.heap@tok))
  :named kinding_PulseCore.Heap2.heap@tok))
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
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
     ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.PredicateExtensionality.fst(23,12-23,28); use=FStar.PredicateExtensionality.fst(23,12-23,28)
        (iff
         ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
          (ApplyTT @x2 @x4))
         ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
          (ApplyTT @x3 @x4))))
       :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
  :named l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PredicateExtensionality.predicate @u0 @x1))
      (HasType @x3 (FStar.PredicateExtensionality.predicate @u0 @x1)))
     (HasType (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid typing_FStar.PredicateExtensionality.peq))
  :named typing_FStar.PredicateExtensionality.peq))
; free var typing
;;; Fact-ids: Name FStar.PredicateExtensionality.predicate; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(20,4-20,13); use=FStar.PredicateExtensionality.fst(20,4-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.PredicateExtensionality.predicate @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PredicateExtensionality.predicate @u0 @x1))
    :qid typing_FStar.PredicateExtensionality.predicate))
  :named typing_FStar.PredicateExtensionality.predicate))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid typing_PulseCore.Heap.heap))
  :named typing_PulseCore.Heap.heap))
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
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(93,4-93,10); use=PulseCore.Heap2.fst(93,4-93,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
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
; typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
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
(declare-fun uu___46 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (p: PulseCore.Heap2.slprop) (q: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap2.equiv p q /\ (forall (pure_result: Prims.unit). p == q ==> p pure_result) ==>
;     FStar.PredicateExtensionality.peq p q /\
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain PulseCore.Heap2.heap p ==
;         FStar.FunctionalExtensionality.on_domain PulseCore.Heap2.heap q ==>
;         p pure_result)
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
       (HasType @x0 (PulseCore.Heap2.slprop uu___46))
       (HasType @x1 (PulseCore.Heap2.slprop uu___46)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap2.fsti(185,14-185,25); use=PulseCore.Heap2.fst(96,32-96,91)
          (Valid
           ;; def=PulseCore.Heap2.fsti(185,14-185,25); use=PulseCore.Heap2.fst(96,32-96,91)
           (PulseCore.Heap2.equiv uu___46 @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(96,32-96,91)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(186,13-186,19); use=PulseCore.Heap2.fst(96,32-96,91)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(186,13-186,19); use=PulseCore.Heap2.fst(96,32-96,91)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(96,32-96,91)
         (and
          ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=PulseCore.Heap2.fst(96,62-96,85)
          (or
           label_3
           ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=PulseCore.Heap2.fst(96,62-96,85)
           (Valid
            ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=PulseCore.Heap2.fst(96,62-96,85)
            (FStar.PredicateExtensionality.peq
             (U_succ uu___46)
             (PulseCore.Heap2.heap uu___46)
             @x0
             @x1)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(96,32-96,91)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.PredicateExtensionality.fst(27,14-27,50); use=PulseCore.Heap2.fst(96,62-96,85)
              (=
               (FStar.FunctionalExtensionality.on_domain
                (U_succ uu___46)
                U_zero
                (PulseCore.Heap2.heap uu___46)
                (Tm_abs_ba7fc23b028c83906b3048237e03bede uu___46)
                @x0)
               (FStar.FunctionalExtensionality.on_domain
                (U_succ uu___46)
                U_zero
                (PulseCore.Heap2.heap uu___46)
                (Tm_abs_ba7fc23b028c83906b3048237e03bede uu___46)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(96,32-96,91)
              (ApplyTT @x2 @x3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.slprop_extensionality, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_f21b465d54e67b56a7f6142d70f10835 (Universe) Term)
; typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(97,30-97,34); use=PulseCore.Heap2.fst(97,30-97,34)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u0)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u0))
    :qid typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
  :named typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
; interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(97,30-97,34); use=PulseCore.Heap2.fst(97,30-97,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0))
    :qid interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
  :named interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
; Encoding query formula : PulseCore.Heap2.heap_prop_is_affine (fun _ -> Prims.l_True)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let emp’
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
   ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(97,30-97,34)
   (or
    label_1
    ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(97,30-97,34)
    (Valid
     ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(97,30-97,34)
     (PulseCore.Heap2.heap_prop_is_affine a (Tm_abs_f21b465d54e67b56a7f6142d70f10835 a)))))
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

; QUERY ID: (PulseCore.Heap2.emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap.of_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap.of_slprop@tok (Universe) Term)
(declare-fun PulseCore.Heap.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.get (Universe Term Term) Term)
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
(declare-fun Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae (Universe Term) Term)
(declare-fun Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 (Universe Term Term) Term)
; f: slprop -> a_heap_prop
(declare-fun Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 (Universe) Term)
; _: heap -> Prims.prop
(declare-fun Tm_arrow_89c3c0ec52f454f058805668bfef6aed (Universe) Term)
(declare-fun Tm_refine_f12c85a454095668d79ddceb173771c5 (Universe) Term)
(declare-fun Tm_refine_fc306130bd395973e91f08919f8e5503 (Universe Term) Term)
; Discriminator definition
(define-fun is-PulseCore.Tags.CONCRETE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Tags.CONCRETE)))
; Discriminator definition
(define-fun is-PulseCore.Tags.GHOST ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Tags.GHOST)))
; interpretation_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,17-173,46); use=PulseCore.Heap.fsti(173,17-173,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u1))
     (and
      ;; def=PulseCore.Heap.fsti(173,17-173,46); use=PulseCore.Heap.fsti(173,17-173,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Heap.slprop @u1))
         (HasType (ApplyTT @x0 @x2) (PulseCore.Heap.a_heap_prop @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
  :named PulseCore.Heap_interpretation_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
; interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u1))
     (and
      ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap.heap @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
  :named PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
; Assumption: PulseCore.Tags.tag__uu___haseq
;;; Fact-ids: Name PulseCore.Tags.tag__uu___haseq; Namespace PulseCore.Tags
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Tags.tag)) :named assumption_PulseCore.Tags.tag__uu___haseq))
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
; Equation for PulseCore.Heap.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.heap_prop_is_affine @u0 @x1)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.Heap.heap @u0)
      (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid defn_equation_PulseCore.Heap.heap_prop_is_affine))
  :named defn_equation_PulseCore.Heap.heap_prop_is_affine))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.CONCRETE@tok PulseCore.Tags.CONCRETE)
  :named equality_tok_PulseCore.Tags.CONCRETE@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.GHOST@tok PulseCore.Tags.GHOST) :named equality_tok_PulseCore.Tags.GHOST@tok))
; Equation for PulseCore.Heap.a_heap_prop
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap.a_heap_prop @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid equation_PulseCore.Heap.a_heap_prop))
  :named equation_PulseCore.Heap.a_heap_prop))
; Equation for PulseCore.Heap.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.Heap.heap_prop_is_affine @u0 @x1))
     ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap.heap @u0))
         (HasType @x3 (PulseCore.Heap.heap @u0))
         ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
          (PulseCore.Heap.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
        (Valid
         ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
         (ApplyTT @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
       :qid equation_PulseCore.Heap.heap_prop_is_affine.1)))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid equation_PulseCore.Heap.heap_prop_is_affine))
  :named equation_PulseCore.Heap.heap_prop_is_affine))
; Equation for PulseCore.Heap2.get
;;; Fact-ids: Name PulseCore.Heap2.get; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(20,4-20,7); use=PulseCore.Heap2.fst(20,4-20,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.get @u0 @x1 @x2)
     (let ((@lb3 @x1))
      (ite
       (is-PulseCore.Tags.CONCRETE @lb3)
       (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x2)
       (ite
        (is-PulseCore.Tags.GHOST @lb3)
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x2))
        Tm_unit))))
    :pattern ((PulseCore.Heap2.get @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.get))
  :named equation_PulseCore.Heap2.get))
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
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid function_token_typing_PulseCore.Heap.a_heap_prop))
  :named function_token_typing_PulseCore.Heap.a_heap_prop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,4-173,13); use=PulseCore.Heap.fsti(173,4-173,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.of_slprop@tok @u0) (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u0))
    :pattern ((PulseCore.Heap.of_slprop@tok @u0))
    :qid function_token_typing_PulseCore.Heap.of_slprop))
  :named function_token_typing_PulseCore.Heap.of_slprop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(162,4-162,10); use=PulseCore.Heap.fsti(162,4-162,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid function_token_typing_PulseCore.Heap.slprop))
  :named function_token_typing_PulseCore.Heap.slprop))
; haseq for Tm_refine_f12c85a454095668d79ddceb173771c5
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0))))
    :qid haseqTm_refine_f12c85a454095668d79ddceb173771c5))
  :named haseqTm_refine_f12c85a454095668d79ddceb173771c5))
; interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u1 @x2) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap.heap @u1)
      (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u1 @x2) @x0))
    :qid interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
  :named interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
; interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x2 @x3) (PulseCore.Heap.disjoint @u1 @x3 @x0))
      (ApplyTT @x2 (PulseCore.Heap.join @u1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
  :named interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.tag (Tm_type U_zero)) :named kinding_PulseCore.Tags.tag@tok))
; kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,17-173,46); use=PulseCore.Heap.fsti(173,17-173,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
  :named kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
; kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
  :named kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)))
     ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap.heap @u0))
         (HasType @x3 (PulseCore.Heap.heap @u0))
         ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
          (PulseCore.Heap.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
        (Valid
         ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
         (ApplyTT @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
       :qid l_quant_interp_3bbaab99f9696b2e59b3d50741551906.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1))))
    :qid l_quant_interp_3bbaab99f9696b2e59b3d50741551906))
  :named l_quant_interp_3bbaab99f9696b2e59b3d50741551906))
; Lemma: PulseCore.Heap.slprop_inj
;;; Fact-ids: Name PulseCore.Heap.slprop_inj; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     ;; def=PulseCore.Heap.fsti(174,34-174,64); use=PulseCore.Heap.fsti(174,34-174,64)
     (= (PulseCore.Heap.as_slprop @u0 (PulseCore.Heap.of_slprop @u0 @x1)) @x1))
    :pattern ((PulseCore.Heap.of_slprop @u0 @x1))
    :qid lemma_PulseCore.Heap.slprop_inj))
  :named lemma_PulseCore.Heap.slprop_inj))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f12c85a454095668d79ddceb173771c5 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u2))
      ;; def=PulseCore.Heap.fsti(153,37-153,58); use=PulseCore.Heap.fsti(153,37-153,58)
      (Valid
       ;; def=PulseCore.Heap.fsti(153,37-153,58); use=PulseCore.Heap.fsti(153,37-153,58)
       (PulseCore.Heap.heap_prop_is_affine @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f12c85a454095668d79ddceb173771c5 @u2)))
    :qid refinement_interpretation_Tm_refine_f12c85a454095668d79ddceb173771c5))
  :named refinement_interpretation_Tm_refine_f12c85a454095668d79ddceb173771c5))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.as_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(172,32-172,70); use=PulseCore.Heap.fsti(172,32-172,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc306130bd395973e91f08919f8e5503 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.slprop @u2))
      ;; def=PulseCore.Heap.fsti(172,41-172,69); use=PulseCore.Heap.fsti(172,41-172,69)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap.heap @u2))
         ;; def=PulseCore.Heap.fsti(172,50-172,69); use=PulseCore.Heap.fsti(172,50-172,69)
         (iff
          ;; def=PulseCore.Heap.fsti(172,50-172,60); use=PulseCore.Heap.fsti(172,50-172,60)
          (Valid
           ;; def=PulseCore.Heap.fsti(172,50-172,60); use=PulseCore.Heap.fsti(172,50-172,60)
           (PulseCore.Heap.interp @u2 @x1 @x4))
          ;; def=PulseCore.Heap.fsti(172,66-172,69); use=PulseCore.Heap.fsti(172,66-172,69)
          (Valid
           ;; def=PulseCore.Heap.fsti(172,66-172,69); use=PulseCore.Heap.fsti(172,66-172,69)
           (ApplyTT @x3 @x4))))
        :qid refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc306130bd395973e91f08919f8e5503 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503))
  :named refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_f12c85a454095668d79ddceb173771c5))
  :named refinement_kinding_Tm_refine_f12c85a454095668d79ddceb173771c5))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,4-173,13); use=PulseCore.Heap.fsti(173,4-173,13)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Heap.fsti(173,4-173,13); use=PulseCore.Heap.fsti(173,4-173,13)
    (forall ((@x1 Term))
     (! (= (ApplyTT (PulseCore.Heap.of_slprop@tok @u0) @x1) (PulseCore.Heap.of_slprop @u0 @x1))
      :pattern ((ApplyTT (PulseCore.Heap.of_slprop@tok @u0) @x1))
      :pattern ((PulseCore.Heap.of_slprop @u0 @x1))
      :qid token_correspondence_PulseCore.Heap.of_slprop.1))
    :pattern ((PulseCore.Heap.of_slprop@tok @u0))
    :qid token_correspondence_PulseCore.Heap.of_slprop))
  :named token_correspondence_PulseCore.Heap.of_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid typing_PulseCore.Heap.a_heap_prop))
  :named typing_PulseCore.Heap.a_heap_prop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.as_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(172,4-172,13); use=PulseCore.Heap.fsti(172,4-172,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.a_heap_prop @u0))
     (HasType
      (PulseCore.Heap.as_slprop @u0 @x1)
      (Tm_refine_fc306130bd395973e91f08919f8e5503 @u0 @x1)))
    :pattern ((PulseCore.Heap.as_slprop @u0 @x1))
    :qid typing_PulseCore.Heap.as_slprop))
  :named typing_PulseCore.Heap.as_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
     (HasType (PulseCore.Heap.heap_prop_is_affine @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid typing_PulseCore.Heap.heap_prop_is_affine))
  :named typing_PulseCore.Heap.heap_prop_is_affine))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.interp; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(167,4-167,10); use=PulseCore.Heap.fsti(167,4-167,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.slprop @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType (PulseCore.Heap.interp @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.interp @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.interp))
  :named typing_PulseCore.Heap.interp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,4-173,13); use=PulseCore.Heap.fsti(173,4-173,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap.of_slprop @u0 @x1) (PulseCore.Heap.a_heap_prop @u0)))
    :pattern ((PulseCore.Heap.of_slprop @u0 @x1))
    :qid typing_PulseCore.Heap.of_slprop))
  :named typing_PulseCore.Heap.of_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(162,4-162,10); use=PulseCore.Heap.fsti(162,4-162,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid typing_PulseCore.Heap.slprop))
  :named typing_PulseCore.Heap.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.get; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(20,4-20,7); use=PulseCore.Heap2.fst(20,4-20,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 PulseCore.Tags.tag) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.Heap2.get @u0 @x1 @x2) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap2.get @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.get))
  :named typing_PulseCore.Heap2.get))
; typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1))
    :qid typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
  :named typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
; typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u0 @x1 @x2)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u0 @x1 @x2))
    :qid typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
  :named typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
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
(declare-fun uu___43 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.of_slprop @u0 @x1) (ApplyTT (PulseCore.Heap.of_slprop@tok @u0) @x1))
    :pattern ((PulseCore.Heap.of_slprop @u0 @x1))
    :qid @kick_partial_app_1b2418f22b3f75e09ffbb9e19d80c85f))
  :named @kick_partial_app_1b2418f22b3f75e09ffbb9e19d80c85f))

(declare-fun Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff (Universe Term Term) Term)
; typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(99,22-99,45); use=PulseCore.Heap2.fst(99,22-99,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u0 @x1 @x2))
    :qid typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
  :named typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
; interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(99,22-99,45); use=PulseCore.Heap2.fst(99,22-99,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u1 @x2 @x3) @x0)
     (ApplyTT (ApplyTT (PulseCore.Heap.of_slprop@tok @u1) @x2) (PulseCore.Heap2.get @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
  :named interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
; Encoding query formula : forall (t: PulseCore.Tags.tag) (p: PulseCore.Heap.slprop).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.heap_prop_is_affine (fun h -> PulseCore.Heap.of_slprop p (PulseCore.Heap2.get t h)
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let llift’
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
      (and (HasType @x0 PulseCore.Tags.tag) (HasType @x1 (PulseCore.Heap.slprop uu___43)))
      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(99,22-99,45)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(99,22-99,45)
       (Valid
        ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(99,22-99,45)
        (PulseCore.Heap2.heap_prop_is_affine
         uu___43
         (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff uu___43 @x1 @x0)))))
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

; QUERY ID: (PulseCore.Heap2.llift, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_Exists (Universe Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 (Universe Term Term Term Term) Term)
; typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
  :named typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
; interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (PulseCore.Heap2.disjoint @u1 @x2 @x0)
        (Prims.eq2 (U_succ @u1) (PulseCore.Heap2.heap @u1) @x3 (PulseCore.Heap2.join @u1 @x2 @x0)))
       (PulseCore.Heap2.interp @u1 @x4 @x2))
      (PulseCore.Heap2.interp @u1 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
  :named interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))

(declare-fun Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 (Universe Term Term Term) Term)
; typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
  :named typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
; interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap2.heap @u1)
      (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x0 @x2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
  :named interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       (U_succ @u0)
       (PulseCore.Heap2.heap @u0)
       (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3)))
     ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
     (exists ((@x4 Term) (@x5 Term))
      (! (and
        (HasType @x4 (PulseCore.Heap2.heap @u0))
        (HasType @x5 (PulseCore.Heap2.heap @u0))
        ;; def=PulseCore.Heap2.fst(105,8-105,24); use=PulseCore.Heap2.fst(105,8-105,24)
        (Valid
         ;; def=PulseCore.Heap2.fst(105,8-105,24); use=PulseCore.Heap2.fst(105,8-105,24)
         (PulseCore.Heap2.disjoint @u0 @x4 @x5))
        ;; def=PulseCore.Heap2.fst(106,8-106,23); use=PulseCore.Heap2.fst(106,8-106,23)
        (= @x1 (PulseCore.Heap2.join @u0 @x4 @x5))
        ;; def=PulseCore.Heap2.fst(107,8-107,20); use=PulseCore.Heap2.fst(107,8-107,20)
        (Valid
         ;; def=PulseCore.Heap2.fst(107,8-107,20); use=PulseCore.Heap2.fst(107,8-107,20)
         (PulseCore.Heap2.interp @u0 @x2 @x4))
        ;; def=PulseCore.Heap2.fst(108,8-108,20); use=PulseCore.Heap2.fst(108,8-108,20)
        (Valid
         ;; def=PulseCore.Heap2.fst(108,8-108,20); use=PulseCore.Heap2.fst(108,8-108,20)
         (PulseCore.Heap2.interp @u0 @x3 @x5)))
       :qid l_quant_interp_006785f76edb4daf13b06d4a9f373607.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        (U_succ @u0)
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_006785f76edb4daf13b06d4a9f373607))
  :named l_quant_interp_006785f76edb4daf13b06d4a9f373607))

(declare-fun Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 (Universe Term Term) Term)
; typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u0 @x1 @x2))
    :qid typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
  :named typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
; interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u1 @x2 @x3) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap2.heap @u1)
      (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x0 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
  :named interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
; Encoding query formula : forall (p1: PulseCore.Heap2.slprop) (p2: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.heap_prop_is_affine (fun h ->
;         exists (h1: PulseCore.Heap2.heap) (h2: PulseCore.Heap2.heap).
;           PulseCore.Heap2.disjoint h1 h2 /\ h == PulseCore.Heap2.join h1 h2 /\
;           PulseCore.Heap2.interp p1 h1 /\ PulseCore.Heap2.interp p2 h2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star’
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
      (and (HasType @x0 (PulseCore.Heap2.slprop a)) (HasType @x1 (PulseCore.Heap2.slprop a)))
      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(104,4-108,20)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(104,4-108,20)
       (Valid
        ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(104,4-108,20)
        (PulseCore.Heap2.heap_prop_is_affine a (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 a @x0 @x1)))))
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

; QUERY ID: (PulseCore.Heap2.star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun b () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; _: a -> slprop
(declare-fun Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 (Term Universe Universe) Term)
; kinding_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,14-109,15); use=PulseCore.Heap2.fst(109,14-109,15)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x0 @u1 @u2)
     (Tm_type (U_max (U_succ @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x0 @u1 @u2)
       (Tm_type (U_max (U_succ @u1) @u2))))
    :qid kinding_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
  :named kinding_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,14-109,15); use=PulseCore.Heap2.fst(109,14-109,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x2 @u3 @u4)))
    :qid PulseCore.Heap2_pre_typing_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
  :named PulseCore.Heap2_pre_typing_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
; interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,14-109,15); use=PulseCore.Heap2.fst(109,14-109,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap2.fst(109,14-109,15); use=PulseCore.Heap2.fst(109,14-109,15)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (PulseCore.Heap2.slprop @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x1 @u2 @u3)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
  :named PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))

(declare-fun Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
  :named typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
; interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u2 @u3 @x4 @x5) @x0)
     (PulseCore.Heap2.interp @u3 (ApplyTT @x4 @x0) @x5))
    :pattern ((ApplyTT (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
  :named interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u0 @u2 @x3 @x4)))
     ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=PulseCore.Heap2.fst(109,54-109,68); use=PulseCore.Heap2.fst(109,54-109,68)
        (Valid
         ;; def=PulseCore.Heap2.fst(109,54-109,68); use=PulseCore.Heap2.fst(109,54-109,68)
         (PulseCore.Heap2.interp @u2 (ApplyTT @x3 @x5) @x4)))
       :qid l_quant_interp_617951838acc752a851ef5cb02e75491.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_617951838acc752a851ef5cb02e75491))
  :named l_quant_interp_617951838acc752a851ef5cb02e75491))

(declare-fun Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 (Universe Universe Term Term) Term)
; typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u0 @u1 @x2 @x3)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
  :named typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
; interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u1 @u2 @x3 @x4) @x0)
     (Prims.l_Exists @u2 @x3 (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x3 @u2 @u1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
  :named interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
; Encoding query formula : forall (a: Type) (f: (_: a -> PulseCore.Heap2.slprop)).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.heap_prop_is_affine (fun h -> exists (x: a). PulseCore.Heap2.interp (f x) h)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let h_exists’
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
       (HasType @x0 (Tm_type b))
       (HasType @x1 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x0 a b)))
      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(109,40-109,68)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(109,40-109,68)
       (Valid
        ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(109,40-109,68)
        (PulseCore.Heap2.heap_prop_is_affine a (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 a b @x0 @x1)))))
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

; QUERY ID: (PulseCore.Heap2.h_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap2.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 (Universe Term Term) Term)
(declare-fun Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_4152576afcfafee641d8a0ae330cb9d2 (Universe Term) Term)
(declare-fun Tm_refine_7645a3b75e20e678bb5c65cd40767eac (Universe) Term)
; Equation for PulseCore.Heap2.a_heap_prop
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap2.a_heap_prop @u0) (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid equation_PulseCore.Heap2.a_heap_prop))
  :named equation_PulseCore.Heap2.a_heap_prop))
; Equation for PulseCore.Heap2.as_slprop
;;; Fact-ids: Name PulseCore.Heap2.as_slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(95,4-95,13); use=PulseCore.Heap2.fst(95,4-95,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap2.as_slprop @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u0)
      U_zero
      (PulseCore.Heap2.heap @u0)
      (Tm_abs_ba7fc23b028c83906b3048237e03bede @u0)
      @x1))
    :pattern ((PulseCore.Heap2.as_slprop @u0 @x1))
    :qid equation_PulseCore.Heap2.as_slprop))
  :named equation_PulseCore.Heap2.as_slprop))
; Equation for PulseCore.Heap2.star
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(102,4-102,8); use=PulseCore.Heap2.fst(102,4-102,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.star @u0 @x1 @x2)
     (PulseCore.Heap2.as_slprop @u0 (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap2.star @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.star))
  :named equation_PulseCore.Heap2.star))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,4-137,15); use=PulseCore.Heap2.fsti(137,4-137,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.a_heap_prop @u0))
    :qid function_token_typing_PulseCore.Heap2.a_heap_prop))
  :named function_token_typing_PulseCore.Heap2.a_heap_prop))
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
; interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (PulseCore.Heap2.disjoint @u1 @x2 @x0)
        (Prims.eq2 (U_succ @u1) (PulseCore.Heap2.heap @u1) @x3 (PulseCore.Heap2.join @u1 @x2 @x0)))
       (PulseCore.Heap2.interp @u1 @x4 @x2))
      (PulseCore.Heap2.interp @u1 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
  :named interpretation_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
; interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u1 @x2 @x3) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap2.heap @u1)
      (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x0 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
  :named interpretation_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
; interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap2.heap @u1)
      (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u1 @x0 @x2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
  :named interpretation_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       (U_succ @u0)
       (PulseCore.Heap2.heap @u0)
       (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3)))
     ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
     (exists ((@x4 Term) (@x5 Term))
      (! (and
        (HasType @x4 (PulseCore.Heap2.heap @u0))
        (HasType @x5 (PulseCore.Heap2.heap @u0))
        ;; def=PulseCore.Heap2.fst(105,8-105,24); use=PulseCore.Heap2.fst(105,8-105,24)
        (Valid
         ;; def=PulseCore.Heap2.fst(105,8-105,24); use=PulseCore.Heap2.fst(105,8-105,24)
         (PulseCore.Heap2.disjoint @u0 @x4 @x5))
        ;; def=PulseCore.Heap2.fst(106,8-106,23); use=PulseCore.Heap2.fst(106,8-106,23)
        (= @x1 (PulseCore.Heap2.join @u0 @x4 @x5))
        ;; def=PulseCore.Heap2.fst(107,8-107,20); use=PulseCore.Heap2.fst(107,8-107,20)
        (Valid
         ;; def=PulseCore.Heap2.fst(107,8-107,20); use=PulseCore.Heap2.fst(107,8-107,20)
         (PulseCore.Heap2.interp @u0 @x2 @x4))
        ;; def=PulseCore.Heap2.fst(108,8-108,20); use=PulseCore.Heap2.fst(108,8-108,20)
        (Valid
         ;; def=PulseCore.Heap2.fst(108,8-108,20); use=PulseCore.Heap2.fst(108,8-108,20)
         (PulseCore.Heap2.interp @u0 @x3 @x5)))
       :qid l_quant_interp_006785f76edb4daf13b06d4a9f373607.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        (U_succ @u0)
        (PulseCore.Heap2.heap @u0)
        (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_006785f76edb4daf13b06d4a9f373607))
  :named l_quant_interp_006785f76edb4daf13b06d4a9f373607))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.as_slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(156,32-156,70); use=PulseCore.Heap2.fst(95,4-95,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4152576afcfafee641d8a0ae330cb9d2 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.slprop @u2))
      ;; def=PulseCore.Heap2.fsti(156,41-156,69); use=PulseCore.Heap2.fst(95,4-95,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap2.heap @u2))
         ;; def=PulseCore.Heap2.fsti(156,50-156,69); use=PulseCore.Heap2.fst(95,4-95,13)
         (iff
          ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fst(95,4-95,13)
          (Valid
           ;; def=PulseCore.Heap2.fsti(156,50-156,60); use=PulseCore.Heap2.fst(95,4-95,13)
           (PulseCore.Heap2.interp @u2 @x1 @x4))
          ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fst(95,4-95,13)
          (Valid
           ;; def=PulseCore.Heap2.fsti(156,66-156,69); use=PulseCore.Heap2.fst(95,4-95,13)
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
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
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
 (! ;; def=PulseCore.Heap2.fst(95,4-95,13); use=PulseCore.Heap2.fst(95,4-95,13)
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
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(102,4-102,8); use=PulseCore.Heap2.fst(102,4-102,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.slprop @u0)) (HasType @x2 (PulseCore.Heap2.slprop @u0)))
     (HasType (PulseCore.Heap2.star @u0 @x1 @x2) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.star @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.star))
  :named typing_PulseCore.Heap2.star))
; typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
  :named typing_Tm_abs_8d10ac2c334a7f76b05a7923cda2a008))
; typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,4-108,20); use=PulseCore.Heap2.fst(104,4-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 @u0 @x1 @x2))
    :qid typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
  :named typing_Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6))
; typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0
;;; Fact-ids: Name PulseCore.Heap2.star; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(104,11-108,20); use=PulseCore.Heap2.fst(104,11-108,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
  :named typing_Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0))
(push) ;; push{1
; universe local constant
(declare-fun uu___63 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.Heap2.slprop) (p2: PulseCore.Heap2.slprop) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.star p1 p2) h ==>
;           PulseCore.Heap2.interp p1 h /\ PulseCore.Heap2.interp p2 h) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let affine_star’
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
       (HasType @x0 (PulseCore.Heap2.slprop uu___63))
       (HasType @x1 (PulseCore.Heap2.slprop uu___63))
       (HasType @x2 (PulseCore.Heap2.heap uu___63)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(110,26-110,28)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fst(110,26-110,28)
               (Valid
                ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fst(110,26-110,28)
                (PulseCore.Heap2.interp uu___63 (PulseCore.Heap2.star uu___63 @x0 @x1) @x2))
               ;; def=PulseCore.Heap2.fsti(203,38-203,62); use=PulseCore.Heap2.fst(110,26-110,28)
               (and
                ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fst(110,26-110,28)
                (or
                 label_2
                 ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fst(110,26-110,28)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fst(110,26-110,28)
                  (PulseCore.Heap2.interp uu___63 @x0 @x2)))
                ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fst(110,26-110,28)
                (or
                 label_3
                 ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fst(110,26-110,28)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fst(110,26-110,28)
                  (PulseCore.Heap2.interp uu___63 @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(110,26-110,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(110,26-110,28)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(110,26-110,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(110,26-110,28)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (PulseCore.Heap2.affine_star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.Heap2.slprop) (p2: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *) PulseCore.Heap2.equiv p1 p2 ==> PulseCore.Heap2.equiv p2 p1
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equiv_symmetric’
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
       (HasType @x0 (PulseCore.Heap2.slprop uu___22))
       (HasType @x1 (PulseCore.Heap2.slprop uu___22))
       ;; def=PulseCore.Heap2.fsti(207,12-207,25); use=PulseCore.Heap2.fst(111,28-111,30)
       (Valid
        ;; def=PulseCore.Heap2.fsti(207,12-207,25); use=PulseCore.Heap2.fst(111,28-111,30)
        (PulseCore.Heap2.equiv uu___22 @x0 @x1)))
      ;; def=PulseCore.Heap2.fsti(207,30-207,43); use=PulseCore.Heap2.fst(111,28-111,30)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(207,30-207,43); use=PulseCore.Heap2.fst(111,28-111,30)
       (Valid
        ;; def=PulseCore.Heap2.fsti(207,30-207,43); use=PulseCore.Heap2.fst(111,28-111,30)
        (PulseCore.Heap2.equiv uu___22 @x1 @x0))))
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

; QUERY ID: (PulseCore.Heap2.equiv_symmetric, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.Heap2.slprop) (p2: PulseCore.Heap2.slprop) (p3: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   PulseCore.Heap2.equiv p1 p2 ==>
;   PulseCore.Heap2.equiv (PulseCore.Heap2.star p1 p3) (PulseCore.Heap2.star p2 p3)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equiv_extensional_on_star’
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
       (HasType @x0 (PulseCore.Heap2.slprop uu___33))
       (HasType @x1 (PulseCore.Heap2.slprop uu___33))
       (HasType @x2 (PulseCore.Heap2.slprop uu___33))
       ;; def=PulseCore.Heap2.fsti(211,12-211,25); use=PulseCore.Heap2.fst(112,41-112,43)
       (Valid
        ;; def=PulseCore.Heap2.fsti(211,12-211,25); use=PulseCore.Heap2.fst(112,41-112,43)
        (PulseCore.Heap2.equiv uu___33 @x0 @x1)))
      ;; def=PulseCore.Heap2.fsti(211,30-211,67); use=PulseCore.Heap2.fst(112,41-112,43)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(211,30-211,67); use=PulseCore.Heap2.fst(112,41-112,43)
       (Valid
        ;; def=PulseCore.Heap2.fsti(211,30-211,67); use=PulseCore.Heap2.fst(112,41-112,43)
        (PulseCore.Heap2.equiv
         uu___33
         (PulseCore.Heap2.star uu___33 @x0 @x2)
         (PulseCore.Heap2.star uu___33 @x1 @x2)))))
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

; QUERY ID: (PulseCore.Heap2.equiv_extensional_on_star, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.empty_heap (Universe) Term)
(declare-fun PulseCore.Heap2.emp (Universe) Term)
(declare-fun PulseCore.Heap2.empty_heap (Universe) Term)
(declare-fun Tm_abs_f21b465d54e67b56a7f6142d70f10835 (Universe) Term)
; Equation for PulseCore.Heap2.emp
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,4-97,7); use=PulseCore.Heap2.fst(97,4-97,7)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.Heap2.emp @u0)
     (PulseCore.Heap2.as_slprop @u0 (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u0)))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid equation_PulseCore.Heap2.emp))
  :named equation_PulseCore.Heap2.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,4-97,7); use=PulseCore.Heap2.fst(97,4-97,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid function_token_typing_PulseCore.Heap2.emp))
  :named function_token_typing_PulseCore.Heap2.emp))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(18,4-18,14); use=PulseCore.Heap2.fst(18,4-18,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid function_token_typing_PulseCore.Heap2.empty_heap))
  :named function_token_typing_PulseCore.Heap2.empty_heap))
; interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,30-97,34); use=PulseCore.Heap2.fst(97,30-97,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0))
    :qid interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
  :named interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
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
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,4-97,7); use=PulseCore.Heap2.fst(97,4-97,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid typing_PulseCore.Heap2.emp))
  :named typing_PulseCore.Heap2.emp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(18,4-18,14); use=PulseCore.Heap2.fst(18,4-18,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid typing_PulseCore.Heap2.empty_heap))
  :named typing_PulseCore.Heap2.empty_heap))
; typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,30-97,34); use=PulseCore.Heap2.fst(97,30-97,34)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u0)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u0))
    :qid typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
  :named typing_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.equiv p (PulseCore.Heap2.star p PulseCore.Heap2.emp) ==> p pure_result) ==>
;     (forall (h: PulseCore.Heap2.heap).
;         PulseCore.Heap2.disjoint h PulseCore.Heap2.empty_heap /\
;         PulseCore.Heap2.join h PulseCore.Heap2.empty_heap == h) /\
;     (forall (pure_result: Prims.unit).
;         (forall (h: PulseCore.Heap2.heap).
;             PulseCore.Heap2.disjoint h PulseCore.Heap2.empty_heap /\
;             PulseCore.Heap2.join h PulseCore.Heap2.empty_heap == h) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let emp_unit’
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
      (HasType @x0 (PulseCore.Heap2.slprop uu___41))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(114,2-114,80)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(215,10-215,36); use=PulseCore.Heap2.fst(114,2-114,80)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(215,10-215,36); use=PulseCore.Heap2.fst(114,2-114,80)
               (Valid
                ;; def=PulseCore.Heap2.fsti(215,10-215,36); use=PulseCore.Heap2.fst(114,2-114,80)
                (PulseCore.Heap2.equiv
                 uu___41
                 @x0
                 (PulseCore.Heap2.star uu___41 @x0 (PulseCore.Heap2.emp uu___41))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap2.fst(114,2-114,80)
         (and
          ;; def=PulseCore.Heap2.fst(114,9-114,80); use=PulseCore.Heap2.fst(114,9-114,80)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (PulseCore.Heap2.heap uu___41))
             ;; def=PulseCore.Heap2.fst(114,32-114,79); use=PulseCore.Heap2.fst(114,32-114,79)
             (and
              ;; def=PulseCore.Heap2.fst(114,32-114,53); use=PulseCore.Heap2.fst(114,32-114,53)
              (or
               label_3
               ;; def=PulseCore.Heap2.fst(114,32-114,53); use=PulseCore.Heap2.fst(114,32-114,53)
               (Valid
                ;; def=PulseCore.Heap2.fst(114,32-114,53); use=PulseCore.Heap2.fst(114,32-114,53)
                (PulseCore.Heap2.disjoint uu___41 @x2 (PulseCore.Heap2.empty_heap uu___41))))
              ;; def=PulseCore.Heap2.fst(114,57-114,79); use=PulseCore.Heap2.fst(114,57-114,79)
              (or
               label_4
               ;; def=PulseCore.Heap2.fst(114,57-114,79); use=PulseCore.Heap2.fst(114,57-114,79)
               (= (PulseCore.Heap2.join uu___41 @x2 (PulseCore.Heap2.empty_heap uu___41)) @x2))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(114,2-114,80)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=PulseCore.Heap2.fst(114,9-114,80); use=PulseCore.Heap2.fst(114,2-114,8)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (PulseCore.Heap2.heap uu___41))
                 ;; def=PulseCore.Heap2.fst(114,32-114,79); use=PulseCore.Heap2.fst(114,2-114,8)
                 (and
                  ;; def=PulseCore.Heap2.fst(114,32-114,53); use=PulseCore.Heap2.fst(114,2-114,8)
                  (Valid
                   ;; def=PulseCore.Heap2.fst(114,32-114,53); use=PulseCore.Heap2.fst(114,2-114,8)
                   (PulseCore.Heap2.disjoint uu___41 @x3 (PulseCore.Heap2.empty_heap uu___41)))
                  ;; def=PulseCore.Heap2.fst(114,57-114,79); use=PulseCore.Heap2.fst(114,2-114,8)
                  (= (PulseCore.Heap2.join uu___41 @x3 (PulseCore.Heap2.empty_heap uu___41)) @x3)))
                :qid @query.5)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(114,2-114,80)
              (ApplyTT @x1 @x2)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.emp_unit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.interp PulseCore.Heap2.emp h ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_emp’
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
      (HasType @x0 (PulseCore.Heap2.heap uu___37))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(115,18-115,20)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.Heap2.fst(115,18-115,20)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.Heap2.fst(115,18-115,20)
               (Valid
                ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.Heap2.fst(115,18-115,20)
                (PulseCore.Heap2.interp uu___37 (PulseCore.Heap2.emp uu___37) @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(115,18-115,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(115,18-115,20)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(115,18-115,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(115,18-115,20)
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

; QUERY ID: (PulseCore.Heap2.intro_emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.hheap (Universe Term) Term)
(declare-fun Tm_refine_6df5131b46d2247dad1442dbc618b817 (Universe Term) Term)
; Equation for PulseCore.Heap2.hheap
;;; Fact-ids: Name PulseCore.Heap2.hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(171,4-171,9); use=PulseCore.Heap2.fsti(171,4-171,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.hheap @u0 @x1) (Tm_refine_6df5131b46d2247dad1442dbc618b817 @u0 @x1))
    :pattern ((PulseCore.Heap2.hheap @u0 @x1))
    :qid equation_PulseCore.Heap2.hheap))
  :named equation_PulseCore.Heap2.hheap))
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (hp: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (h0: PulseCore.Heap2.hheap hp)
;             (h1: PulseCore.Heap2.heap{PulseCore.Heap2.disjoint h0 h1}).
;             PulseCore.Heap2.interp hp h0 <==> PulseCore.Heap2.interp hp (PulseCore.Heap2.join h0 h1)
;         ) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let interp_depends_only_on’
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
      (HasType @x0 (PulseCore.Heap2.slprop a))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(119,32-119,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(227,6-228,49); use=PulseCore.Heap2.fst(119,32-119,34)
              (forall ((@x3 Term) (@x4 Term))
               (! (implies
                 (and
                  (HasType @x3 (PulseCore.Heap2.hheap a @x0))
                  (HasType @x4 (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c a @x3)))
                 ;; def=PulseCore.Heap2.fsti(228,8-228,48); use=PulseCore.Heap2.fst(119,32-119,34)
                 (or
                  label_2
                  ;; def=PulseCore.Heap2.fsti(228,8-228,48); use=PulseCore.Heap2.fst(119,32-119,34)
                  (iff
                   ;; def=PulseCore.Heap2.fsti(228,8-228,20); use=PulseCore.Heap2.fst(119,32-119,34)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(228,8-228,20); use=PulseCore.Heap2.fst(119,32-119,34)
                    (PulseCore.Heap2.interp a @x0 @x3))
                   ;; def=PulseCore.Heap2.fsti(228,26-228,48); use=PulseCore.Heap2.fst(119,32-119,34)
                   (Valid
                    ;; def=PulseCore.Heap2.fsti(228,26-228,48); use=PulseCore.Heap2.fst(119,32-119,34)
                    (PulseCore.Heap2.interp a @x0 (PulseCore.Heap2.join a @x3 @x4))))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(119,32-119,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(119,32-119,34)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(119,32-119,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(119,32-119,34)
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

; QUERY ID: (PulseCore.Heap2.interp_depends_only_on, 1)
; STATUS: unsat
