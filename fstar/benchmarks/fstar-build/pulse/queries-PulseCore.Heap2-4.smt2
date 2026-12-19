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
(declare-fun Prims.l_Exists (Universe Term Term) Term)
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
(declare-fun PulseCore.Heap2.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap2.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.equiv (Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap2.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun Tm_abs_330d8b9e4936657fd26002b3c12dde4a (Universe Term Term) Term)
(declare-fun Tm_abs_6f14471b97cce6e7146b26934f611058 (Universe Term Term) Term)
(declare-fun Tm_abs_78ec8a5cfd41137617f79c77673ea294 (Universe Term) Term)
(declare-fun Tm_abs_8d10ac2c334a7f76b05a7923cda2a008 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_9967f6f52d1190ba35e9027b2deb9cb6 (Universe Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_ba7fc23b028c83906b3048237e03bede (Universe) Term)
(declare-fun Tm_abs_f8feb88b28da5d8a9e74a16a0abe6fe0 (Universe Term Term Term) Term)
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
(declare-fun Tm_refine_4152576afcfafee641d8a0ae330cb9d2 (Universe Term) Term)
(declare-fun Tm_refine_7645a3b75e20e678bb5c65cd40767eac (Universe) Term)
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
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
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
(declare-fun uu___66 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.Heap2.slprop)
;   (p2: PulseCore.Heap2.slprop)
;   (q1: PulseCore.Heap2.slprop)
;   (q2: PulseCore.Heap2.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap2.equiv p1 q1 /\ PulseCore.Heap2.equiv p2 q2 /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.equiv (PulseCore.Heap2.star p1 p2) (PulseCore.Heap2.star q1 q2) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_congruence’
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
       (HasType @x0 (PulseCore.Heap2.slprop uu___66))
       (HasType @x1 (PulseCore.Heap2.slprop uu___66))
       (HasType @x2 (PulseCore.Heap2.slprop uu___66))
       (HasType @x3 (PulseCore.Heap2.slprop uu___66)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap2.fsti(320,20-320,33); use=PulseCore.Heap2.fst(190,34-190,36)
          (Valid
           ;; def=PulseCore.Heap2.fsti(320,20-320,33); use=PulseCore.Heap2.fst(190,34-190,36)
           (PulseCore.Heap2.equiv uu___66 @x0 @x2))
          ;; def=PulseCore.Heap2.fsti(320,37-320,50); use=PulseCore.Heap2.fst(190,34-190,36)
          (Valid
           ;; def=PulseCore.Heap2.fsti(320,37-320,50); use=PulseCore.Heap2.fst(190,34-190,36)
           (PulseCore.Heap2.equiv uu___66 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(190,34-190,36)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(321,19-321,56); use=PulseCore.Heap2.fst(190,34-190,36)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(321,19-321,56); use=PulseCore.Heap2.fst(190,34-190,36)
               (Valid
                ;; def=PulseCore.Heap2.fsti(321,19-321,56); use=PulseCore.Heap2.fst(190,34-190,36)
                (PulseCore.Heap2.equiv
                 uu___66
                 (PulseCore.Heap2.star uu___66 @x0 @x1)
                 (PulseCore.Heap2.star uu___66 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(190,34-190,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(190,34-190,36)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(190,34-190,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(190,34-190,36)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (PulseCore.Heap2.star_congruence, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___5 () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_194ac047d561a4a7aaa2605d609ae546 (Universe Term) Term)
; typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(192,9-192,10); use=PulseCore.Heap2.fst(192,33-192,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u0 @x1)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u0 @x1))
    :qid typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
  :named typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
; interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fst(192,9-192,10); use=PulseCore.Heap2.fst(192,33-192,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u1 @x2) @x0) @x2)
    :pattern ((ApplyTT (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
  :named interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
; Encoding query formula : forall (p: Prims.prop).
;   (* - Could not prove post-condition *) PulseCore.Heap2.heap_prop_is_affine (fun _ -> p)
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
      ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(192,33-192,34)
      (or
       label_1
       ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(192,33-192,34)
       (Valid
        ;; def=PulseCore.Heap2.fsti(137,37-137,58); use=PulseCore.Heap2.fst(192,33-192,34)
        (PulseCore.Heap2.heap_prop_is_affine
         uu___5
         (Tm_abs_194ac047d561a4a7aaa2605d609ae546 uu___5 @x0)))))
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

; QUERY ID: (PulseCore.Heap2.pure, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.pure (Universe Term) Term)
(declare-fun Tm_abs_194ac047d561a4a7aaa2605d609ae546 (Universe Term) Term)
; Equation for PulseCore.Heap2.pure
;;; Fact-ids: Name PulseCore.Heap2.pure; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(192,4-192,8); use=PulseCore.Heap2.fst(192,4-192,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap2.pure @u0 @x1)
     (PulseCore.Heap2.as_slprop @u0 (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u0 @x1)))
    :pattern ((PulseCore.Heap2.pure @u0 @x1))
    :qid equation_PulseCore.Heap2.pure))
  :named equation_PulseCore.Heap2.pure))
; interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546
;;; Fact-ids: Name PulseCore.Heap2.pure; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(192,9-192,10); use=PulseCore.Heap2.fst(192,33-192,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u1 @x2) @x0) @x2)
    :pattern ((ApplyTT (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
  :named interpretation_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.pure; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(192,4-192,8); use=PulseCore.Heap2.fst(192,4-192,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.Heap2.pure @u0 @x1) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.pure @u0 @x1))
    :qid typing_PulseCore.Heap2.pure))
  :named typing_PulseCore.Heap2.pure))
; typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546
;;; Fact-ids: Name PulseCore.Heap2.pure; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(192,9-192,10); use=PulseCore.Heap2.fst(192,33-192,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u0 @x1)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_194ac047d561a4a7aaa2605d609ae546 @u0 @x1))
    :qid typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
  :named typing_Tm_abs_194ac047d561a4a7aaa2605d609ae546))
(push) ;; push{1
; universe local constant
(declare-fun uu___52 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop) (q: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         ((p <==> q) ==> PulseCore.Heap2.equiv (PulseCore.Heap2.pure p) (PulseCore.Heap2.pure q)) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit). ((p <==> q) <==> p == q) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_equiv’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(193,21-193,64)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (implies
               ;; def=PulseCore.Heap2.fsti(331,11-331,21); use=PulseCore.Heap2.fst(193,21-193,64)
               (iff
                ;; def=PulseCore.Heap2.fst(193,15-193,16); use=PulseCore.Heap2.fst(193,15-193,16)
                (Valid
                 ;; def=PulseCore.Heap2.fst(193,15-193,16); use=PulseCore.Heap2.fst(193,15-193,16)
                 @x0)
                ;; def=PulseCore.Heap2.fst(193,17-193,18); use=PulseCore.Heap2.fst(193,17-193,18)
                (Valid
                 ;; def=PulseCore.Heap2.fst(193,17-193,18); use=PulseCore.Heap2.fst(193,17-193,18)
                 @x1))
               ;; def=PulseCore.Heap2.fsti(331,26-331,49); use=PulseCore.Heap2.fst(193,21-193,64)
               (or
                label_2
                ;; def=PulseCore.Heap2.fsti(331,26-331,49); use=PulseCore.Heap2.fst(193,21-193,64)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(331,26-331,49); use=PulseCore.Heap2.fst(193,21-193,64)
                 (PulseCore.Heap2.equiv
                  uu___52
                  (PulseCore.Heap2.pure uu___52 @x0)
                  (PulseCore.Heap2.pure uu___52 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(193,21-193,64)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=PulseCore.Heap2.fst(193,55-193,60)
             (iff
              ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=PulseCore.Heap2.fst(193,55-193,60)
              (iff
               ;; def=PulseCore.Heap2.fst(193,15-193,16); use=PulseCore.Heap2.fst(193,61-193,62)
               (Valid
                ;; def=PulseCore.Heap2.fst(193,15-193,16); use=PulseCore.Heap2.fst(193,61-193,62)
                @x0)
               ;; def=PulseCore.Heap2.fst(193,17-193,18); use=PulseCore.Heap2.fst(193,63-193,64)
               (Valid
                ;; def=PulseCore.Heap2.fst(193,17-193,18); use=PulseCore.Heap2.fst(193,63-193,64)
                @x1))
              ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=PulseCore.Heap2.fst(193,55-193,60)
              (= @x0 @x1)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(193,21-193,64)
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

; QUERY ID: (PulseCore.Heap2.pure_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (q: Prims.prop) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.pure q) h <==> q) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_interp’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (PulseCore.Heap2.heap a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(194,22-194,24)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(335,11-335,37); use=PulseCore.Heap2.fst(194,22-194,24)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(335,11-335,37); use=PulseCore.Heap2.fst(194,22-194,24)
               (iff
                ;; def=PulseCore.Heap2.fsti(335,12-335,29); use=PulseCore.Heap2.fst(194,22-194,24)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(335,12-335,29); use=PulseCore.Heap2.fst(194,22-194,24)
                 (PulseCore.Heap2.interp a (PulseCore.Heap2.pure a @x0) @x1))
                ;; def=PulseCore.Heap2.fst(194,16-194,17); use=PulseCore.Heap2.fst(194,16-194,17)
                (Valid
                 ;; def=PulseCore.Heap2.fst(194,16-194,17); use=PulseCore.Heap2.fst(194,16-194,17)
                 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(194,22-194,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(194,22-194,24)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(194,22-194,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(194,22-194,24)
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

; QUERY ID: (PulseCore.Heap2.pure_interp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.emp (Universe) Term)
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
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,4-97,7); use=PulseCore.Heap2.fst(97,4-97,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid function_token_typing_PulseCore.Heap2.emp))
  :named function_token_typing_PulseCore.Heap2.emp))
; interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,30-97,34); use=PulseCore.Heap2.fst(97,30-97,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_f21b465d54e67b56a7f6142d70f10835 @u1) @x0))
    :qid interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
  :named interpretation_Tm_abs_f21b465d54e67b56a7f6142d70f10835))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(97,4-97,7); use=PulseCore.Heap2.fst(97,4-97,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid typing_PulseCore.Heap2.emp))
  :named typing_PulseCore.Heap2.emp))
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.Heap2.slprop) (q: Prims.prop) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.star p (PulseCore.Heap2.pure q)) h <==>
;           PulseCore.Heap2.interp (PulseCore.Heap2.star p PulseCore.Heap2.emp) h /\ q) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_star_interp’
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
       (HasType @x0 (PulseCore.Heap2.slprop a))
       (HasType @x1 Prims.prop)
       (HasType @x2 (PulseCore.Heap2.heap a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(195,29-195,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(339,11-340,41); use=PulseCore.Heap2.fst(195,29-195,31)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(339,11-340,41); use=PulseCore.Heap2.fst(195,29-195,31)
               (iff
                ;; def=PulseCore.Heap2.fsti(339,12-339,38); use=PulseCore.Heap2.fst(195,29-195,31)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(339,12-339,38); use=PulseCore.Heap2.fst(195,29-195,31)
                 (PulseCore.Heap2.interp
                  a
                  (PulseCore.Heap2.star a @x0 (PulseCore.Heap2.pure a @x1))
                  @x2))
                ;; def=PulseCore.Heap2.fsti(340,12-340,40); use=PulseCore.Heap2.fst(195,29-195,31)
                (and
                 ;; def=PulseCore.Heap2.fsti(340,12-340,35); use=PulseCore.Heap2.fst(195,29-195,31)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(340,12-340,35); use=PulseCore.Heap2.fst(195,29-195,31)
                  (PulseCore.Heap2.interp a (PulseCore.Heap2.star a @x0 (PulseCore.Heap2.emp a)) @x2))
                 ;; def=PulseCore.Heap2.fst(195,23-195,24); use=PulseCore.Heap2.fst(195,23-195,24)
                 (Valid
                  ;; def=PulseCore.Heap2.fst(195,23-195,24); use=PulseCore.Heap2.fst(195,23-195,24)
                  @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(195,29-195,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(195,29-195,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(195,29-195,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(195,29-195,31)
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.pure_star_interp, 1)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
; Constructor
(declare-fun PulseCore.Heap.Ref (Universe Term Term Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Heap.Ref_@a (Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@p (Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@v (Term) Term)
; Constructor
(declare-fun PulseCore.Heap.cell (Universe) Term)
(declare-fun PulseCore.Heap.select (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.ghost (Universe Term) Term)
(declare-fun PulseCore.Heap2.select_ghost (Universe Term Term) Term)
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
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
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
; Discriminator definition
(define-fun is-PulseCore.Heap.Ref ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 109)
  (=
   __@x0
   (PulseCore.Heap.Ref
    (PulseCore.Heap.Ref_@0 __@x0)
    (PulseCore.Heap.Ref_@a __@x0)
    (PulseCore.Heap.Ref_@p __@x0)
    (PulseCore.Heap.Ref_@v __@x0)))))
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 109 (Term_constr_id (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)))
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid constructor_distinct_PulseCore.Heap.Ref))
  :named constructor_distinct_PulseCore.Heap.Ref))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Universe))
   (! (= 103 (Term_constr_id (PulseCore.Heap.cell @u0)))
    :pattern ((PulseCore.Heap.cell @u0))
    :qid constructor_distinct_PulseCore.Heap.cell))
  :named constructor_distinct_PulseCore.Heap.cell))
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
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1))
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid data_elim_PulseCore.Heap.Ref))
  :named data_elim_PulseCore.Heap.Ref))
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
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2))
     (HasTypeFuel @u0 (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :pattern ((HasTypeFuel @u0 (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid data_typing_intro_PulseCore.Heap.Ref@tok))
  :named data_typing_intro_PulseCore.Heap.Ref@tok))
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
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for PulseCore.Heap2.ghost
;;; Fact-ids: Name PulseCore.Heap2.ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(14,4-14,9); use=PulseCore.Heap2.fst(14,4-14,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.ghost @u0 @x1) (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))
    :pattern ((PulseCore.Heap2.ghost @u0 @x1))
    :qid equation_PulseCore.Heap2.ghost))
  :named equation_PulseCore.Heap2.ghost))
; Equation for PulseCore.Heap2.select_ghost
;;; Fact-ids: Name PulseCore.Heap2.select_ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(202,4-202,16); use=PulseCore.Heap2.fst(202,4-202,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.select_ghost @u0 @x1 @x2)
     (PulseCore.Heap.select
      @u0
      @x1
      (FStar.Ghost.reveal
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x2))))
    :pattern ((PulseCore.Heap2.select_ghost @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.select_ghost))
  :named equation_PulseCore.Heap2.select_ghost))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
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
; inversion axiom
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.Heap.cell @u2))
     (and (is-PulseCore.Heap.Ref @x1) (= @u2 (PulseCore.Heap.Ref_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.Heap.cell @u2)))
    :qid fuel_guarded_inversion_PulseCore.Heap.cell))
  :named fuel_guarded_inversion_PulseCore.Heap.cell))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.cell @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.cell @u0))
    :qid kinding_PulseCore.Heap.cell@tok))
  :named kinding_PulseCore.Heap.cell@tok))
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
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@0 (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @u0)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@0))
  :named projection_inverse_PulseCore.Heap.Ref_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@a (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x1)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@a))
  :named projection_inverse_PulseCore.Heap.Ref_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@p (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x2)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@p))
  :named projection_inverse_PulseCore.Heap.Ref_@p))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@v (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x3)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@v))
  :named projection_inverse_PulseCore.Heap.Ref_@v))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; subterm ordering
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid subterm_ordering_PulseCore.Heap.Ref))
  :named subterm_ordering_PulseCore.Heap.Ref))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.select; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(52,4-52,10); use=PulseCore.Heap.fsti(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType
      (PulseCore.Heap.select @u0 @x1 @x2)
      (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))))
    :pattern ((PulseCore.Heap.select @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.select))
  :named typing_PulseCore.Heap.select))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(14,4-14,9); use=PulseCore.Heap2.fst(14,4-14,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType
      (PulseCore.Heap2.ghost @u0 @x1)
      (FStar.Ghost.erased (U_succ @u0) (PulseCore.Heap.heap @u0))))
    :pattern ((PulseCore.Heap2.ghost @u0 @x1))
    :qid typing_PulseCore.Heap2.ghost))
  :named typing_PulseCore.Heap2.ghost))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.select_ghost; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(202,4-202,16); use=PulseCore.Heap2.fst(202,4-202,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType
      (PulseCore.Heap2.select_ghost @u0 @x1 @x2)
      (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))))
    :pattern ((PulseCore.Heap2.select_ghost @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.select_ghost))
  :named typing_PulseCore.Heap2.select_ghost))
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (i: Prims.nat) (m: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.select_ghost i m == PulseCore.Heap.select i (PulseCore.Heap2.ghost m) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let select_ghost_interp’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (PulseCore.Heap2.heap a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fst(203,30-203,32)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Heap2.fsti(359,8-359,50); use=PulseCore.Heap2.fst(203,30-203,32)
              (or
               label_2
               ;; def=PulseCore.Heap2.fsti(359,8-359,50); use=PulseCore.Heap2.fst(203,30-203,32)
               (=
                (PulseCore.Heap2.select_ghost a @x0 @x1)
                (PulseCore.Heap.select
                 a
                 @x0
                 (FStar.Ghost.reveal
                  (U_succ a)
                  (PulseCore.Heap.heap a)
                  (PulseCore.Heap2.ghost a @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(203,30-203,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(203,30-203,32)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(203,30-203,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fst(203,30-203,32)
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

; QUERY ID: (PulseCore.Heap2.select_ghost_interp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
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
; Discriminator definition
(define-fun is-PulseCore.Tags.CONCRETE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 PulseCore.Tags.CONCRETE)))
; Discriminator definition
(define-fun is-PulseCore.Tags.GHOST ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 PulseCore.Tags.GHOST)))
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
;;; Fact-ids: Name PulseCore.Tags.tag; Namespace PulseCore.Tags; Name PulseCore.Tags.GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.CONCRETE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.tag (Tm_type U_zero)) :named kinding_PulseCore.Tags.tag@tok))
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
(declare-fun uu___62 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: PulseCore.Tags.tag) (i: Prims.nat) (h: PulseCore.Heap2.heap).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option PulseCore.Heap.cell)).
;     (forall (x: FStar.Pervasives.Native.option PulseCore.Heap.cell).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     ~(CONCRETE? t) /\ ~(GHOST? t) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let select_either’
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
       (HasType @x1 Prims.nat)
       (HasType @x2 (PulseCore.Heap2.heap uu___62)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (Prims.pure_post
            (U_succ uu___62)
            (FStar.Pervasives.Native.option (U_succ uu___62) (PulseCore.Heap.cell uu___62))))
          ;; def=Prims.fst(368,29-368,90); use=PulseCore.Heap2.fsti(361,2-363,29)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fsti(361,2-363,29)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Heap2.fsti(361,2-363,29)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2))
          ;; def=PulseCore.Heap2.fsti(360,19-360,20); use=PulseCore.Heap2.fsti(361,8-361,9)
          (not
           ;; def=PulseCore.Heap2.fsti(360,19-360,20); use=PulseCore.Heap2.fsti(361,8-361,9)
           (BoxBool_proj_0 (PulseCore.Tags.uu___is_CONCRETE @x0)))
          ;; def=PulseCore.Heap2.fsti(360,19-360,20); use=PulseCore.Heap2.fsti(361,8-361,9)
          (not
           ;; def=PulseCore.Heap2.fsti(360,19-360,20); use=PulseCore.Heap2.fsti(361,8-361,9)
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

; QUERY ID: (PulseCore.Heap2.select_either, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun PulseCore.Heap.full_heap_pred (Universe Term) Term)
(declare-fun PulseCore.Heap2.full_heap_pred (Universe Term) Term)
(declare-fun PulseCore.Heap2.full_hheap (Universe Term) Term)
(declare-fun PulseCore.Heap2.hheap (Universe Term) Term)
(declare-fun PulseCore.Heap2.pre_action (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Tags.IMMUTABLE () Term)
; data constructor proxy: PulseCore.Tags.IMMUTABLE
(declare-fun PulseCore.Tags.IMMUTABLE@tok () Term)
; Constructor
(declare-fun PulseCore.Tags.MUTABLE () Term)
; data constructor proxy: PulseCore.Tags.MUTABLE
(declare-fun PulseCore.Tags.MUTABLE@tok () Term)
; Constructor
(declare-fun PulseCore.Tags.ONLY_GHOST () Term)
; data constructor proxy: PulseCore.Tags.ONLY_GHOST
(declare-fun PulseCore.Tags.ONLY_GHOST@tok () Term)
; Constructor
(declare-fun PulseCore.Tags.mutability () Term)
(declare-fun Tm_abs_10b4b89001bd840deb028ddaedd05304 (Term Universe Universe Term) Term)
; x: a -> Prims.GTot Type
(declare-fun Tm_arrow_0ef7e23917f1728df7914782b4b55db1 (Term Universe Universe) Term)
; h0: full_hheap fp -> x: a & full_hheap (fp' x)
(declare-fun Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 (Universe Term Universe Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 (Term Universe Universe) Term)
(declare-fun Tm_refine_6df5131b46d2247dad1442dbc618b817 (Universe Term) Term)
(declare-fun Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 (Universe Term) Term)
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.Tags.IMMUTABLE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 122) (= __@x0 PulseCore.Tags.IMMUTABLE)))
; Discriminator definition
(define-fun is-PulseCore.Tags.MUTABLE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 124) (= __@x0 PulseCore.Tags.MUTABLE)))
; Discriminator definition
(define-fun is-PulseCore.Tags.ONLY_GHOST ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 120) (= __@x0 PulseCore.Tags.ONLY_GHOST)))
; interpretation_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(374,7-374,50); use=PulseCore.Heap2.fsti(374,7-374,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 @u1 @x2 @u3 @x4 @x5))
     (and
      ;; def=PulseCore.Heap2.fsti(374,7-374,50); use=PulseCore.Heap2.fsti(374,7-374,50)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (PulseCore.Heap2.full_hheap @u1 @x2))
         (HasType
          (ApplyTT @x0 @x6)
          (Prims.dtuple2
           @u3
           (U_succ @u1)
           @x4
           (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x4 @u1 @u3 @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 @u1 @x2 @u3 @x4 @x5)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6))
  :named PulseCore.Heap2_interpretation_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6))
; interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(195,15-196,33); use=PulseCore.Heap2.fsti(196,18-196,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap2.fsti(195,15-196,33); use=PulseCore.Heap2.fsti(196,18-196,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (PulseCore.Heap2.slprop @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x1 @u2 @u3)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
  :named PulseCore.Heap2_interpretation_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1))
; interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type (U_succ @u2))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x1 @u2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
  :named PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
; Assumption: PulseCore.Tags.mutability__uu___haseq
;;; Fact-ids: Name PulseCore.Tags.mutability__uu___haseq; Namespace PulseCore.Tags
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Tags.mutability))
  :named assumption_PulseCore.Tags.mutability__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= 122 (Term_constr_id PulseCore.Tags.IMMUTABLE))
  :named constructor_distinct_PulseCore.Tags.IMMUTABLE))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= 124 (Term_constr_id PulseCore.Tags.MUTABLE))
  :named constructor_distinct_PulseCore.Tags.MUTABLE))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= 120 (Term_constr_id PulseCore.Tags.ONLY_GHOST))
  :named constructor_distinct_PulseCore.Tags.ONLY_GHOST))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= 114 (Term_constr_id PulseCore.Tags.mutability))
  :named constructor_distinct_PulseCore.Tags.mutability))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(9,4-9,13); use=PulseCore.Tags.fst(9,4-9,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Tags.IMMUTABLE PulseCore.Tags.mutability)
    :pattern ((HasTypeFuel @u0 PulseCore.Tags.IMMUTABLE PulseCore.Tags.mutability))
    :qid data_typing_intro_PulseCore.Tags.IMMUTABLE@tok))
  :named data_typing_intro_PulseCore.Tags.IMMUTABLE@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(10,4-10,11); use=PulseCore.Tags.fst(10,4-10,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Tags.MUTABLE PulseCore.Tags.mutability)
    :pattern ((HasTypeFuel @u0 PulseCore.Tags.MUTABLE PulseCore.Tags.mutability))
    :qid data_typing_intro_PulseCore.Tags.MUTABLE@tok))
  :named data_typing_intro_PulseCore.Tags.MUTABLE@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(8,4-8,14); use=PulseCore.Tags.fst(8,4-8,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Tags.ONLY_GHOST PulseCore.Tags.mutability)
    :pattern ((HasTypeFuel @u0 PulseCore.Tags.ONLY_GHOST PulseCore.Tags.mutability))
    :qid data_typing_intro_PulseCore.Tags.ONLY_GHOST@tok))
  :named data_typing_intro_PulseCore.Tags.ONLY_GHOST@tok))
; Equation for PulseCore.Heap2.full_heap_pred
;;; Fact-ids: Name PulseCore.Heap2.full_heap_pred; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(200,4-200,18); use=PulseCore.Heap2.fst(200,4-200,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap2.full_heap_pred @u0 @x1)
     (Prims.l_and
      (PulseCore.Heap.full_heap_pred @u0 (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1))
      (PulseCore.Heap.full_heap_pred
       @u0
       (FStar.Ghost.reveal
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1)))))
    :pattern ((PulseCore.Heap2.full_heap_pred @u0 @x1))
    :qid defn_equation_PulseCore.Heap2.full_heap_pred))
  :named defn_equation_PulseCore.Heap2.full_heap_pred))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.IMMUTABLE@tok PulseCore.Tags.IMMUTABLE)
  :named equality_tok_PulseCore.Tags.IMMUTABLE@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.MUTABLE@tok PulseCore.Tags.MUTABLE)
  :named equality_tok_PulseCore.Tags.MUTABLE@tok))
; equality for proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (= PulseCore.Tags.ONLY_GHOST@tok PulseCore.Tags.ONLY_GHOST)
  :named equality_tok_PulseCore.Tags.ONLY_GHOST@tok))
; Equation for PulseCore.Heap2.full_heap_pred
;;; Fact-ids: Name PulseCore.Heap2.full_heap_pred; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(200,4-200,18); use=PulseCore.Heap2.fst(200,4-200,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.Heap2.full_heap_pred @u0 @x1))
     ;; def=PulseCore.Heap2.fst(200,23-200,78); use=PulseCore.Heap2.fst(200,23-200,78)
     (and
      ;; def=PulseCore.Heap2.fst(200,23-200,50); use=PulseCore.Heap2.fst(200,23-200,50)
      (Valid
       ;; def=PulseCore.Heap2.fst(200,23-200,50); use=PulseCore.Heap2.fst(200,23-200,50)
       (PulseCore.Heap.full_heap_pred @u0 (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1)))
      ;; def=PulseCore.Heap2.fst(200,54-200,78); use=PulseCore.Heap2.fst(200,54-200,78)
      (Valid
       ;; def=PulseCore.Heap2.fst(200,54-200,78); use=PulseCore.Heap2.fst(200,54-200,78)
       (PulseCore.Heap.full_heap_pred
        @u0
        (FStar.Ghost.reveal
         (U_succ @u0)
         (PulseCore.Heap.heap @u0)
         (PulseCore.Heap2.__proj__Mkheap__item__ghost @u0 @x1))))))
    :pattern ((PulseCore.Heap2.full_heap_pred @u0 @x1))
    :qid equation_PulseCore.Heap2.full_heap_pred))
  :named equation_PulseCore.Heap2.full_heap_pred))
; Equation for PulseCore.Heap2.full_hheap
;;; Fact-ids: Name PulseCore.Heap2.full_hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(350,4-350,14); use=PulseCore.Heap2.fsti(350,4-350,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.full_hheap @u0 @x1) (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u0 @x1))
    :pattern ((PulseCore.Heap2.full_hheap @u0 @x1))
    :qid equation_PulseCore.Heap2.full_hheap))
  :named equation_PulseCore.Heap2.full_hheap))
; Equation for PulseCore.Heap2.hheap
;;; Fact-ids: Name PulseCore.Heap2.hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(171,4-171,9); use=PulseCore.Heap2.fsti(171,4-171,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.hheap @u0 @x1) (Tm_refine_6df5131b46d2247dad1442dbc618b817 @u0 @x1))
    :pattern ((PulseCore.Heap2.hheap @u0 @x1))
    :qid equation_PulseCore.Heap2.hheap))
  :named equation_PulseCore.Heap2.hheap))
; Equation for PulseCore.Heap2.pre_action
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(371,4-371,14); use=PulseCore.Heap2.fsti(371,4-371,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap2.pre_action @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 @u0 @x2 @u1 @x3 @x4))
    :pattern ((PulseCore.Heap2.pre_action @u0 @u1 @x2 @x3 @x4))
    :qid equation_PulseCore.Heap2.pre_action))
  :named equation_PulseCore.Heap2.pre_action))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; inversion axiom
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! ;; def=PulseCore.Tags.fst(7,5-7,15); use=PulseCore.Tags.fst(7,5-7,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Tags.mutability)
     (or
      (is-PulseCore.Tags.ONLY_GHOST @x1)
      (is-PulseCore.Tags.IMMUTABLE @x1)
      (is-PulseCore.Tags.MUTABLE @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Tags.mutability))
    :qid fuel_guarded_inversion_PulseCore.Tags.mutability))
  :named fuel_guarded_inversion_PulseCore.Tags.mutability))
; haseq for Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1
;;; Fact-ids: Name PulseCore.Heap2.full_hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(350,20-350,51); use=PulseCore.Heap2.fsti(350,20-350,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (PulseCore.Heap2.hheap @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u0 @x1))))
    :qid haseqTm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
  :named haseqTm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
; interpretation_Tm_abs_10b4b89001bd840deb028ddaedd05304
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(374,31-374,49); use=PulseCore.Heap2.fsti(374,31-374,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x1 @u2 @u3 @x4) @x0)
     (PulseCore.Heap2.full_hheap @u2 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_10b4b89001bd840deb028ddaedd05304))
  :named interpretation_Tm_abs_10b4b89001bd840deb028ddaedd05304))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.mutability (Tm_type U_zero))
  :named kinding_PulseCore.Tags.mutability@tok))
; kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ (U_succ @u1)))))
    :pattern
     ((HasType
       (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ (U_succ @u1))))))
    :qid kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
  :named kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
; kinding_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(374,7-374,50); use=PulseCore.Heap2.fsti(374,7-374,50)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 @u0 @x1 @u2 @x3 @x4)
     (Tm_type (U_max @u2 (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_20a8ea950ce8592894b1cc791232bbe6 @u0 @x1 @u2 @x3 @x4)
       (Tm_type (U_max @u2 (U_succ @u0)))))
    :qid kinding_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6))
  :named kinding_Tm_arrow_20a8ea950ce8592894b1cc791232bbe6))
; kinding_Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(195,15-196,33); use=PulseCore.Heap2.fsti(196,18-196,33)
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
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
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
;;; Fact-ids: Name PulseCore.Heap2.full_hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(350,20-350,51); use=PulseCore.Heap2.fsti(350,20-350,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.hheap @u2 @x3))
      ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(350,33-350,49)
      (Valid
       ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(350,33-350,49)
       (PulseCore.Heap2.full_heap_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
  :named refinement_interpretation_Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.full_hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(350,20-350,51); use=PulseCore.Heap2.fsti(350,20-350,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
  :named refinement_kinding_Tm_refine_d9f2ae46add1b9b12c83bbae1bf8bff1))
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(383,4-383,18); use=PulseCore.Heap.fsti(383,4-383,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.heap @u0))
     (HasType (PulseCore.Heap.full_heap_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap.full_heap_pred @u0 @x1))
    :qid typing_PulseCore.Heap.full_heap_pred))
  :named typing_PulseCore.Heap.full_heap_pred))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.full_heap_pred; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(200,4-200,18); use=PulseCore.Heap2.fst(200,4-200,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.Heap2.full_heap_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap2.full_heap_pred @u0 @x1))
    :qid typing_PulseCore.Heap2.full_heap_pred))
  :named typing_PulseCore.Heap2.full_heap_pred))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.full_hheap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(350,4-350,14); use=PulseCore.Heap2.fsti(350,4-350,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.slprop @u0))
     (HasType (PulseCore.Heap2.full_hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap2.full_hheap @u0 @x1))
    :qid typing_PulseCore.Heap2.full_hheap))
  :named typing_PulseCore.Heap2.full_hheap))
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
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(371,4-371,14); use=PulseCore.Heap2.fsti(371,4-371,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Heap2.slprop @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x3 @u0 @u1)))
     (HasType (PulseCore.Heap2.pre_action @u0 @u1 @x2 @x3 @x4) (Tm_type (U_max @u1 (U_succ @u0)))))
    :pattern ((PulseCore.Heap2.pre_action @u0 @u1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap2.pre_action))
  :named typing_PulseCore.Heap2.pre_action))
; typing_Tm_abs_10b4b89001bd840deb028ddaedd05304
;;; Fact-ids: Name PulseCore.Heap2.pre_action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(374,31-374,49); use=PulseCore.Heap2.fsti(374,31-374,49)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 @u1 @u2 @x3)
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2))
    :pattern ((Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_10b4b89001bd840deb028ddaedd05304))
  :named typing_Tm_abs_10b4b89001bd840deb028ddaedd05304))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.IMMUTABLE@tok PulseCore.Tags.mutability)
  :named typing_tok_PulseCore.Tags.IMMUTABLE@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.MUTABLE@tok PulseCore.Tags.mutability)
  :named typing_tok_PulseCore.Tags.MUTABLE@tok))
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Tags.mutability; Namespace PulseCore.Tags; Name PulseCore.Tags.ONLY_GHOST; Namespace PulseCore.Tags; Name PulseCore.Tags.IMMUTABLE; Namespace PulseCore.Tags; Name PulseCore.Tags.MUTABLE; Namespace PulseCore.Tags
(assert
 (! (HasType PulseCore.Tags.ONLY_GHOST@tok PulseCore.Tags.mutability)
  :named typing_tok_PulseCore.Tags.ONLY_GHOST@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (a: Type)
;   (fp: PulseCore.Heap2.slprop)
;   (fp': (_: a -> PulseCore.Heap2.slprop))
;   (immut: PulseCore.Tags.mutability)
;   (f: PulseCore.Heap2.pre_action fp a fp').
;   (* - Could not prove post-condition *)
;   forall (frame: PulseCore.Heap2.slprop).
;     (* - Could not prove post-condition *)
;     forall (h0: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame))
;       (pure_result: Prims.unit).
;       (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==>
;         PulseCore.Heap2.interp fp h0 /\ PulseCore.Heap2.interp frame h0) ==>
;       (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==> PulseCore.Heap2.interp fp h0) /\
;       (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;           h0 == any_result ==>
;           (forall (any_result: x: a & PulseCore.Heap2.full_hheap (fp' x)).
;               f h0 == any_result ==>
;               (forall (b: a) (b: PulseCore.Heap2.full_hheap (fp' b)).
;                   any_result == (| b, b |) ==>
;                   PulseCore.Heap2.interp (PulseCore.Heap2.star (fp' b) frame) b ==>
;                   (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 /\
;                     PulseCore.Heap2.full_heap_pred h0 ==>
;                     PulseCore.Heap2.full_heap_pred h0) /\
;                   (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;                       h0 == any_result ==>
;                       PulseCore.Heap2.interp (fp' b) b /\ PulseCore.Heap2.full_heap_pred b ==>
;                       PulseCore.Heap2.full_heap_pred b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_frame_preserving’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (PulseCore.Heap2.slprop b))
       (HasType @x2 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x0 b a))
       (HasType @x3 PulseCore.Tags.mutability)
       (HasType @x4 (PulseCore.Heap2.pre_action b a @x1 @x0 @x2)))
      ;; def=PulseCore.Heap2.fsti(409,2-413,40); use=PulseCore.Heap2.fsti(409,2-413,40)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.Heap2.slprop b))
         ;; def=PulseCore.Heap2.fsti(409,29-413,40); use=PulseCore.Heap2.fsti(409,29-413,40)
         (forall ((@x6 Term) (@x7 Term))
          (! (implies
            (and
             (HasType @x6 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
             (HasType @x7 Prims.unit)
             ;; def=PulseCore.Heap2.fsti(203,10-203,64); use=PulseCore.Heap2.fsti(410,6-410,17)
             (implies
              ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(410,6-410,17)
              (Valid
               ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(410,6-410,17)
               (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
              ;; def=PulseCore.Heap2.fsti(203,38-203,62); use=PulseCore.Heap2.fsti(410,6-410,17)
              (and
               ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(410,6-410,17)
               (Valid
                ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(410,6-410,17)
                (PulseCore.Heap2.interp b @x1 @x6))
               ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(410,6-410,17)
               (Valid
                ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(410,6-410,17)
                (PulseCore.Heap2.interp b @x5 @x6)))))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(409,29-413,40)
            (and
             (implies
              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(411,26-411,28)
              (Valid
               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(411,26-411,28)
               (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(411,26-411,28)
              (or
               label_1
               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(411,26-411,28)
               (Valid
                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(411,26-411,28)
                (PulseCore.Heap2.interp b @x1 @x6))))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(409,29-413,40)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
                 ;; def=PulseCore.Heap2.fsti(374,4-409,32); use=PulseCore.Heap2.fsti(409,29-413,40)
                 (= @x6 @x8))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(409,29-413,40)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType
                     @x9
                     (Prims.dtuple2
                      a
                      (U_succ b)
                      @x0
                      (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 b a @x2)))
                    ;; def=PulseCore.Heap2.fsti(411,10-411,28); use=PulseCore.Heap2.fsti(411,10-411,28)
                    (= (ApplyTT @x4 @x6) @x9))
                   ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(409,29-413,40)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType @x10 @x0)
                      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(409,29-413,40)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 (PulseCore.Heap2.full_hheap b (ApplyTT @x2 @x10)))
                          ;; def=PulseCore.Heap2.fsti(411,10-411,21); use=PulseCore.Heap2.fsti(411,10-411,21)
                          (=
                           @x9
                           (Prims.Mkdtuple2
                            a
                            (U_succ b)
                            @x0
                            (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 b a @x2)
                            @x10
                            @x11))
                          ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
                          (Valid
                           ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
                           (PulseCore.Heap2.interp
                            b
                            (PulseCore.Heap2.star b (ApplyTT @x2 @x10) @x5)
                            @x11)))
                         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(412,6-413,39)
                         (and
                          (implies
                           ;; def=PulseCore.Heap2.fsti(171,39-350,49); use=PulseCore.Heap2.fsti(413,34-413,36)
                           (and
                            ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(413,34-413,36)
                            (Valid
                             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(413,34-413,36)
                             (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
                            ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(413,34-413,36)
                            (Valid
                             ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(413,34-413,36)
                             (PulseCore.Heap2.full_heap_pred b @x6)))
                           ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,34-413,36)
                           (or
                            label_2
                            ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,34-413,36)
                            (Valid
                             ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,34-413,36)
                             (PulseCore.Heap2.full_heap_pred b @x6))))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(412,6-413,39)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType
                               @x12
                               (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
                              ;; def=PulseCore.Heap2.fsti(386,7-409,32); use=PulseCore.Heap2.fsti(412,6-413,39)
                              (= @x6 @x12)
                              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(413,37-413,39)
                              (Valid
                               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(413,37-413,39)
                               (PulseCore.Heap2.interp b (ApplyTT @x2 @x10) @x11))
                              ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(413,37-413,39)
                              (Valid
                               ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(413,37-413,39)
                               (PulseCore.Heap2.full_heap_pred b @x11)))
                             ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,37-413,39)
                             (or
                              label_3
                              ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,37-413,39)
                              (Valid
                               ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(413,37-413,39)
                               (PulseCore.Heap2.full_heap_pred b @x11))))
                            :qid @query.7))))
                        :qid @query.6)))
                     :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.is_frame_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.action (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap2.concrete (Universe Term) Term)
(declare-fun PulseCore.Heap2.full_heap (Universe) Term)
(declare-fun PulseCore.Heap2.is_frame_preserving (Universe Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_81c4c5680d45746b43017684329e8c46 (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_ae096f61473684f4867b5968d4c3028a (Universe Term Term Term Term) Term)
; frame: slprop -> Prims.GTot prop
(declare-fun Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 (Universe) Term)
; h0: full_hheap (star fp frame) -> Prims.GTot prop
(declare-fun Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b (Universe Term Term) Term)
(declare-fun Tm_refine_7b96ade6ddc19f9e67663320b84957d0 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b641aa54612d0dffcc139780a0d3e955 (Universe) Term)
; interpretation_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,17-409,27); use=PulseCore.Heap2.fsti(409,9-409,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 @u1))
     (and
      ;; def=PulseCore.Heap2.fsti(409,17-409,27); use=PulseCore.Heap2.fsti(409,9-409,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap2.slprop @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5))
  :named PulseCore.Heap2_interpretation_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5))
; interpretation_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,33-409,61); use=PulseCore.Heap2.fsti(409,29-409,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Heap2.fsti(409,33-409,61); use=PulseCore.Heap2.fsti(409,29-409,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap2.full_hheap @u1 (PulseCore.Heap2.star @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b @u1 @x2 @x3)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b))
  :named PulseCore.Heap2_interpretation_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b))
; Equation for PulseCore.Heap2.is_frame_preserving
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(402,4-402,23); use=PulseCore.Heap2.fsti(402,4-402,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap2.slprop @u1)
      (Tm_abs_ae096f61473684f4867b5968d4c3028a @u1 @x3 @x4 @x5 @x6)))
    :pattern ((PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_PulseCore.Heap2.is_frame_preserving))
  :named defn_equation_PulseCore.Heap2.is_frame_preserving))
; Equation for PulseCore.Heap2.action
;;; Fact-ids: Name PulseCore.Heap2.action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(416,4-416,10); use=PulseCore.Heap2.fsti(416,4-416,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Heap2.action @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u0 @u1 @x4 @x3 @x5 @x2))
    :pattern ((PulseCore.Heap2.action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Heap2.action))
  :named equation_PulseCore.Heap2.action))
; Equation for PulseCore.Heap2.concrete
;;; Fact-ids: Name PulseCore.Heap2.concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(13,4-13,12); use=PulseCore.Heap2.fst(13,4-13,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.concrete @u0 @x1) (PulseCore.Heap2.__proj__Mkheap__item__concrete @u0 @x1))
    :pattern ((PulseCore.Heap2.concrete @u0 @x1))
    :qid equation_PulseCore.Heap2.concrete))
  :named equation_PulseCore.Heap2.concrete))
; Equation for PulseCore.Heap2.full_heap
;;; Fact-ids: Name PulseCore.Heap2.full_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(348,4-348,13); use=PulseCore.Heap2.fsti(348,4-348,13)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap2.full_heap @u0) (Tm_refine_b641aa54612d0dffcc139780a0d3e955 @u0))
    :pattern ((PulseCore.Heap2.full_heap @u0))
    :qid equation_PulseCore.Heap2.full_heap))
  :named equation_PulseCore.Heap2.full_heap))
; Equation for PulseCore.Heap2.is_frame_preserving
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(402,4-402,23); use=PulseCore.Heap2.fsti(402,4-402,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     ;; def=PulseCore.Heap2.fsti(409,2-413,40); use=PulseCore.Heap2.fsti(409,2-413,40)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and
         (HasType @x7 (PulseCore.Heap2.slprop @u1))
         (HasType @x8 (PulseCore.Heap2.full_hheap @u1 (PulseCore.Heap2.star @u1 @x3 @x7))))
        (let ((@lb9 (ApplyTT @x6 @x8)))
         ;; def=PulseCore.Heap2.fsti(412,6-413,39); use=PulseCore.Heap2.fsti(412,6-413,39)
         (and
          ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
          (Valid
           ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
           (PulseCore.Heap2.interp
            @u1
            (PulseCore.Heap2.star @u1 (ApplyTT @x4 (Prims.Mkdtuple2_@_1 @lb9)) @x7)
            (Prims.Mkdtuple2_@_2 @lb9)))
          (let ((@lb10 @x5))
           (ite
            (is-PulseCore.Tags.ONLY_GHOST @lb10)
            ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(413,6-413,26)
            (=
             (PulseCore.Heap2.concrete @u1 @x8)
             (PulseCore.Heap2.concrete @u1 (Prims.Mkdtuple2_@_2 @lb9)))
            (implies
             (is-PulseCore.Tags.IMMUTABLE @lb10)
             ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(413,6-413,26)
             (= @x8 (Prims.Mkdtuple2_@_2 @lb9))))))))
       :qid equation_PulseCore.Heap2.is_frame_preserving.1)))
    :pattern ((PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap2.is_frame_preserving))
  :named equation_PulseCore.Heap2.is_frame_preserving))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.full_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(348,4-348,13); use=PulseCore.Heap2.fsti(348,4-348,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.full_heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.full_heap @u0))
    :qid function_token_typing_PulseCore.Heap2.full_heap))
  :named function_token_typing_PulseCore.Heap2.full_heap))
; haseq for Tm_refine_7b96ade6ddc19f9e67663320b84957d0
;;; Fact-ids: Name PulseCore.Heap2.action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(418,2-418,52); use=PulseCore.Heap2.fsti(418,2-418,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ @u0) @u1)
       (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max (U_succ @u0) @u1) (PulseCore.Heap2.pre_action @u0 @u1 @x3 @x2 @x4))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ @u0) @u1)
        (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_7b96ade6ddc19f9e67663320b84957d0))
  :named haseqTm_refine_7b96ade6ddc19f9e67663320b84957d0))
; interpretation_Tm_abs_81c4c5680d45746b43017684329e8c46
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,29-413,40); use=PulseCore.Heap2.fsti(409,29-413,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_81c4c5680d45746b43017684329e8c46 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (ApplyTT @x6 @x0)))
      (Prims.l_and
       (PulseCore.Heap2.interp
        @u1
        (PulseCore.Heap2.star @u1 (ApplyTT @x4 (Prims.Mkdtuple2_@_1 @lb7)) @x3)
        (Prims.Mkdtuple2_@_2 @lb7))
       (let ((@lb8 @x5))
        (ite
         (is-PulseCore.Tags.ONLY_GHOST @lb8)
         (Prims.eq2
          (U_succ @u1)
          (PulseCore.Heap.heap @u1)
          (PulseCore.Heap2.concrete @u1 @x0)
          (PulseCore.Heap2.concrete @u1 (Prims.Mkdtuple2_@_2 @lb7)))
         (ite
          (is-PulseCore.Tags.IMMUTABLE @lb8)
          (Prims.eq2 (U_succ @u1) (PulseCore.Heap2.full_heap @u1) @x0 (Prims.Mkdtuple2_@_2 @lb7))
          Prims.l_True))))))
    :pattern ((ApplyTT (Tm_abs_81c4c5680d45746b43017684329e8c46 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_81c4c5680d45746b43017684329e8c46))
  :named interpretation_Tm_abs_81c4c5680d45746b43017684329e8c46))
; interpretation_Tm_abs_ae096f61473684f4867b5968d4c3028a
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,29-413,40); use=PulseCore.Heap2.fsti(409,29-413,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_ae096f61473684f4867b5968d4c3028a @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap2.full_hheap @u1 (PulseCore.Heap2.star @u1 @x2 @x0))
      (Tm_abs_81c4c5680d45746b43017684329e8c46 @u1 @x2 @x0 @x3 @x4 @x5)))
    :pattern ((ApplyTT (Tm_abs_ae096f61473684f4867b5968d4c3028a @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_ae096f61473684f4867b5968d4c3028a))
  :named interpretation_Tm_abs_ae096f61473684f4867b5968d4c3028a))
; kinding_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,17-409,27); use=PulseCore.Heap2.fsti(409,9-409,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5))
  :named kinding_Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5))
; kinding_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,33-409,61); use=PulseCore.Heap2.fsti(409,29-409,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b))
  :named kinding_Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,2-413,40); use=PulseCore.Heap2.fsti(409,2-413,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap2.slprop @u0)
       (Tm_abs_ae096f61473684f4867b5968d4c3028a @u0 @x1 @x2 @x3 @x4)))
     ;; def=PulseCore.Heap2.fsti(409,2-413,40); use=PulseCore.Heap2.fsti(409,2-413,40)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 (PulseCore.Heap2.slprop @u0))
         (HasType @x6 (PulseCore.Heap2.full_hheap @u0 (PulseCore.Heap2.star @u0 @x1 @x5))))
        (let ((@lb7 (ApplyTT @x4 @x6)))
         ;; def=PulseCore.Heap2.fsti(412,6-413,39); use=PulseCore.Heap2.fsti(412,6-413,39)
         (and
          ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
          (Valid
           ;; def=PulseCore.Heap2.fsti(412,6-412,36); use=PulseCore.Heap2.fsti(412,6-412,36)
           (PulseCore.Heap2.interp
            @u0
            (PulseCore.Heap2.star @u0 (ApplyTT @x2 (Prims.Mkdtuple2_@_1 @lb7)) @x5)
            (Prims.Mkdtuple2_@_2 @lb7)))
          (let ((@lb8 @x3))
           (ite
            (is-PulseCore.Tags.ONLY_GHOST @lb8)
            ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(413,6-413,26)
            (=
             (PulseCore.Heap2.concrete @u0 @x6)
             (PulseCore.Heap2.concrete @u0 (Prims.Mkdtuple2_@_2 @lb7)))
            (implies
             (is-PulseCore.Tags.IMMUTABLE @lb8)
             ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(413,6-413,26)
             (= @x6 (Prims.Mkdtuple2_@_2 @lb7))))))))
       :qid l_quant_interp_d8010d93cc5f7f7bda5d7688feb85bef.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap2.slprop @u0)
        (Tm_abs_ae096f61473684f4867b5968d4c3028a @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_d8010d93cc5f7f7bda5d7688feb85bef))
  :named l_quant_interp_d8010d93cc5f7f7bda5d7688feb85bef))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(418,2-418,52); use=PulseCore.Heap2.fsti(418,2-418,52)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.pre_action @u2 @u3 @x5 @x4 @x6))
      ;; def=PulseCore.Heap2.fsti(418,25-418,50); use=PulseCore.Heap2.fsti(418,25-418,50)
      (Valid
       ;; def=PulseCore.Heap2.fsti(418,25-418,50); use=PulseCore.Heap2.fsti(418,25-418,50)
       (PulseCore.Heap2.is_frame_preserving @u3 @u2 @x4 @x5 @x6 @x7 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_7b96ade6ddc19f9e67663320b84957d0))
  :named refinement_interpretation_Tm_refine_7b96ade6ddc19f9e67663320b84957d0))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.full_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(348,16-348,43); use=PulseCore.Heap2.fsti(348,16-348,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b641aa54612d0dffcc139780a0d3e955 @u2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(348,25-348,41)
      (Valid
       ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(348,25-348,41)
       (PulseCore.Heap2.full_heap_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b641aa54612d0dffcc139780a0d3e955 @u2)))
    :qid refinement_interpretation_Tm_refine_b641aa54612d0dffcc139780a0d3e955))
  :named refinement_interpretation_Tm_refine_b641aa54612d0dffcc139780a0d3e955))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(418,2-418,52); use=PulseCore.Heap2.fsti(418,2-418,52)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ @u0) @u1)))
    :pattern
     ((HasType
       (Tm_refine_7b96ade6ddc19f9e67663320b84957d0 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ @u0) @u1))))
    :qid refinement_kinding_Tm_refine_7b96ade6ddc19f9e67663320b84957d0))
  :named refinement_kinding_Tm_refine_7b96ade6ddc19f9e67663320b84957d0))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.action; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(416,4-416,10); use=PulseCore.Heap2.fsti(416,4-416,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 PulseCore.Tags.mutability)
      (HasType @x3 (PulseCore.Heap2.slprop @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x4 @u0 @u1)))
     (HasType (PulseCore.Heap2.action @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 (U_succ @u0)))))
    :pattern ((PulseCore.Heap2.action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Heap2.action))
  :named typing_PulseCore.Heap2.action))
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
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.full_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(348,4-348,13); use=PulseCore.Heap2.fsti(348,4-348,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.full_heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.full_heap @u0))
    :qid typing_PulseCore.Heap2.full_heap))
  :named typing_PulseCore.Heap2.full_heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(402,4-402,23); use=PulseCore.Heap2.fsti(402,4-402,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (PulseCore.Heap2.slprop @u1))
      (HasType @x4 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x2 @u1 @u0))
      (HasType @x5 PulseCore.Tags.mutability)
      (HasType @x6 (PulseCore.Heap2.pre_action @u1 @u0 @x3 @x2 @x4)))
     (HasType (PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((PulseCore.Heap2.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap2.is_frame_preserving))
  :named typing_PulseCore.Heap2.is_frame_preserving))
; typing_Tm_abs_81c4c5680d45746b43017684329e8c46
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,29-413,40); use=PulseCore.Heap2.fsti(409,29-413,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_81c4c5680d45746b43017684329e8c46 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_dc4cc2976a5be9a391a896d19ac6295b @u0 @x1 @x2))
    :pattern ((Tm_abs_81c4c5680d45746b43017684329e8c46 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_81c4c5680d45746b43017684329e8c46))
  :named typing_Tm_abs_81c4c5680d45746b43017684329e8c46))
; typing_Tm_abs_ae096f61473684f4867b5968d4c3028a
;;; Fact-ids: Name PulseCore.Heap2.is_frame_preserving; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(409,29-413,40); use=PulseCore.Heap2.fsti(409,29-413,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_ae096f61473684f4867b5968d4c3028a @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_cc10928173ee4e30f6113a7d5ce11de5 @u0))
    :pattern ((Tm_abs_ae096f61473684f4867b5968d4c3028a @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_ae096f61473684f4867b5968d4c3028a))
  :named typing_Tm_abs_ae096f61473684f4867b5968d4c3028a))
(push) ;; push{1
; universe local constant
(declare-fun b () Universe)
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




(declare-fun Tm_refine_17645c469cc428f4d62db24e775c3d53 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ @u0)))
    :pattern
     ((HasType
       (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_17645c469cc428f4d62db24e775c3d53))
  :named refinement_kinding_Tm_refine_17645c469cc428f4d62db24e775c3d53))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (PulseCore.Heap2.full_hheap @u2 (PulseCore.Heap2.star @u2 (ApplyTT @x5 @x6) @x7)))
      (let ((@lb8 @x4))
       (ite
        (is-PulseCore.Tags.ONLY_GHOST @lb8)
        ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(424,2-426,13)
        (= (PulseCore.Heap2.concrete @u2 @x3) (PulseCore.Heap2.concrete @u2 @x1))
        (implies
         (is-PulseCore.Tags.IMMUTABLE @lb8)
         ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(424,2-426,13)
         (= @x3 @x1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_17645c469cc428f4d62db24e775c3d53))
  :named refinement_interpretation_Tm_refine_17645c469cc428f4d62db24e775c3d53))
; haseq for Tm_refine_17645c469cc428f4d62db24e775c3d53
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_succ @u0) (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_succ @u0)
       (PulseCore.Heap2.full_hheap @u0 (PulseCore.Heap2.star @u0 (ApplyTT @x3 @x4) @x5)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ @u0)
        (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_17645c469cc428f4d62db24e775c3d53))
  :named haseqTm_refine_17645c469cc428f4d62db24e775c3d53))

(declare-fun
 Tm_abs_ae7d784497c04dd781fe6a18352063ef
 (Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_ae7d784497c04dd781fe6a18352063ef
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_ae7d784497c04dd781fe6a18352063ef @x0 @u1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2))
    :pattern ((Tm_abs_ae7d784497c04dd781fe6a18352063ef @x0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_ae7d784497c04dd781fe6a18352063ef))
  :named typing_Tm_abs_ae7d784497c04dd781fe6a18352063ef))
; interpretation_Tm_abs_ae7d784497c04dd781fe6a18352063ef
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_ae7d784497c04dd781fe6a18352063ef @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Tm_refine_17645c469cc428f4d62db24e775c3d53 @u2 @x4 @x5 @x6 @x0 @x7))
    :pattern ((ApplyTT (Tm_abs_ae7d784497c04dd781fe6a18352063ef @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_ae7d784497c04dd781fe6a18352063ef))
  :named interpretation_Tm_abs_ae7d784497c04dd781fe6a18352063ef))


; Encoding query formula : forall (mut: PulseCore.Tags.mutability)
;   (fp: PulseCore.Heap2.slprop)
;   (a: Type)
;   (fp': (_: a -> PulseCore.Heap2.slprop))
;   (act: PulseCore.Heap2.action fp a fp')
;   (frame: PulseCore.Heap2.slprop)
;   (h0: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;   (forall (x: a).
;       (* - Could not prove post-condition *)
;       forall (h1: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star (fp' x) frame)).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 /\
;           PulseCore.Heap2.full_heap_pred h0 ==>
;           PulseCore.Heap2.full_heap_pred h0) /\
;         (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;             h0 == any_result ==>
;             PulseCore.Heap2.interp (PulseCore.Heap2.star (fp' x) frame) h1 /\
;             PulseCore.Heap2.full_heap_pred h1 ==>
;             PulseCore.Heap2.full_heap_pred h1)) /\
;   (forall (pure_result: Prims.unit).
;       (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==>
;         PulseCore.Heap2.interp fp h0 /\ PulseCore.Heap2.interp frame h0) ==>
;       (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==> PulseCore.Heap2.interp fp h0) /\
;       (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;           h0 == any_result ==>
;           (forall (any_result: x: a & PulseCore.Heap2.full_hheap (fp' x)).
;               act h0 == any_result ==>
;               (forall (x: a).
;                   (* - Could not prove post-condition *)
;                   forall (h1: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star (fp' x) frame)).
;                     (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 /\
;                       PulseCore.Heap2.full_heap_pred h0 ==>
;                       PulseCore.Heap2.full_heap_pred h0) /\
;                     (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame))
;                       .
;                         h0 == any_result ==>
;                         PulseCore.Heap2.interp (PulseCore.Heap2.star (fp' x) frame) h1 /\
;                         PulseCore.Heap2.full_heap_pred h1 ==>
;                         PulseCore.Heap2.full_heap_pred h1)) /\
;               (forall (b: a) (b: PulseCore.Heap2.full_hheap (fp' b)).
;                   any_result == (| b, b |) ==>
;                   (forall (x: a).
;                       (* - Could not prove post-condition *)
;                       forall (h1: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star (fp' x) frame)).
;                         (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 /\
;                           PulseCore.Heap2.full_heap_pred h0 ==>
;                           PulseCore.Heap2.full_heap_pred h0) /\
;                         (forall (any_result:
;                             PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;                             h0 == any_result ==>
;                             PulseCore.Heap2.interp (PulseCore.Heap2.star (fp' x) frame) h1 /\
;                             PulseCore.Heap2.full_heap_pred h1 ==>
;                             PulseCore.Heap2.full_heap_pred h1)) /\
;                   (forall (any_result: (_: a -> Prims.GTot Type)).
;                       (fun x ->
;                           h1:
;                           PulseCore.Heap2.full_hheap (PulseCore.Heap2.star (fp' x) frame)
;                             { (match mut with
;                                 | PulseCore.Tags.ONLY_GHOST ->
;                                   PulseCore.Heap2.concrete h0 == PulseCore.Heap2.concrete h1
;                                 | PulseCore.Tags.IMMUTABLE -> h0 == h1
;                                 | _ -> Prims.l_True)
;                               <:
;                               Prims.prop }) ==
;                       any_result ==>
;                       (PulseCore.Heap2.interp (fp' b) b ==>
;                         PulseCore.Heap2.interp (PulseCore.Heap2.star (fp' b) frame) b) /\
;                       (match mut with
;                         | PulseCore.Tags.ONLY_GHOST ->
;                           PulseCore.Heap2.concrete h0 == PulseCore.Heap2.concrete b
;                         | PulseCore.Tags.IMMUTABLE -> h0 == b
;                         | _ -> Prims.l_True))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let apply_action’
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
       (HasType @x0 PulseCore.Tags.mutability)
       (HasType @x1 (PulseCore.Heap2.slprop b))
       (HasType @x2 (Tm_type a))
       (HasType @x3 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x2 b a))
       (HasType @x4 (PulseCore.Heap2.action b a @x0 @x1 @x2 @x3))
       (HasType @x5 (PulseCore.Heap2.slprop b))
       (HasType @x6 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5))))
      ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(424,2-426,13)
      (and
       ;; def=PulseCore.Heap2.fsti(424,2-426,13); use=PulseCore.Heap2.fsti(424,2-426,13)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 @x2)
          ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
          (forall ((@x8 Term))
           (! (implies
             (HasType
              @x8
              (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b (ApplyTT @x3 @x7) @x5)))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,2-426,13)
             (and
              (implies
               ;; def=PulseCore.Heap2.fsti(171,39-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
               (and
                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                 (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
                ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                 (PulseCore.Heap2.full_heap_pred b @x6)))
               ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,73-423,75)
               (or
                label_1
                ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                 (PulseCore.Heap2.full_heap_pred b @x6))))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,2-426,13)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
                  ;; def=PulseCore.Heap2.fsti(386,7-422,27); use=PulseCore.Heap2.fsti(424,2-426,13)
                  (= @x6 @x9)
                  ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                  (Valid
                   ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                   (PulseCore.Heap2.interp b (PulseCore.Heap2.star b (ApplyTT @x3 @x7) @x5) @x8))
                  ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                  (Valid
                   ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                   (PulseCore.Heap2.full_heap_pred b @x8)))
                 ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,76-423,78)
                 (or
                  label_2
                  ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                  (Valid
                   ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                   (PulseCore.Heap2.full_heap_pred b @x8))))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(424,2-424,13)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=PulseCore.Heap2.fsti(203,10-203,64); use=PulseCore.Heap2.fsti(424,2-424,13)
           (implies
            ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(424,2-424,13)
            (Valid
             ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(424,2-424,13)
             (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
            ;; def=PulseCore.Heap2.fsti(203,38-203,62); use=PulseCore.Heap2.fsti(424,2-424,13)
            (and
             ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(424,2-424,13)
             (Valid
              ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(424,2-424,13)
              (PulseCore.Heap2.interp b @x1 @x6))
             ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(424,2-424,13)
             (Valid
              ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(424,2-424,13)
              (PulseCore.Heap2.interp b @x5 @x6)))))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,2-426,13)
          (and
           (implies
            ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(425,24-425,26)
            (Valid
             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(425,24-425,26)
             (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
            ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(425,24-425,26)
            (or
             label_3
             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(425,24-425,26)
             (Valid
              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(425,24-425,26)
              (PulseCore.Heap2.interp b @x1 @x6))))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,2-426,13)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
               ;; def=PulseCore.Heap2.fsti(374,4-422,27); use=PulseCore.Heap2.fsti(424,2-426,13)
               (= @x6 @x8))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,2-426,13)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType
                   @x9
                   (Prims.dtuple2
                    a
                    (U_succ b)
                    @x2
                    (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x2 b a @x3)))
                  ;; def=PulseCore.Heap2.fsti(425,6-425,26); use=PulseCore.Heap2.fsti(425,6-425,26)
                  (= (ApplyTT @x4 @x6) @x9))
                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,2-426,13)
                 (and
                  ;; def=PulseCore.Heap2.fsti(424,26-426,13); use=PulseCore.Heap2.fsti(424,26-426,13)
                  (forall ((@x10 Term))
                   (! (implies
                     (HasType @x10 @x2)
                     ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,26-426,13)
                     (forall ((@x11 Term))
                      (! (implies
                        (HasType
                         @x11
                         (PulseCore.Heap2.full_hheap
                          b
                          (PulseCore.Heap2.star b (ApplyTT @x3 @x10) @x5)))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,26-426,13)
                        (and
                         (implies
                          ;; def=PulseCore.Heap2.fsti(171,39-350,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                          (and
                           ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                           (Valid
                            ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                            (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
                           ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                           (Valid
                            ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                            (PulseCore.Heap2.full_heap_pred b @x6)))
                          ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,73-423,75)
                          (or
                           label_4
                           ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,26-426,13)
                           (Valid
                            ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,26-426,13)
                            (PulseCore.Heap2.full_heap_pred b @x6))))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,26-426,13)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType
                              @x12
                              (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
                             ;; def=PulseCore.Heap2.fsti(386,7-422,27); use=PulseCore.Heap2.fsti(424,26-426,13)
                             (= @x6 @x12)
                             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                              (PulseCore.Heap2.interp
                               b
                               (PulseCore.Heap2.star b (ApplyTT @x3 @x10) @x5)
                               @x11))
                             ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,26-426,13)
                              (PulseCore.Heap2.full_heap_pred b @x11)))
                            ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,76-423,78)
                            (or
                             label_5
                             ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,26-426,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,26-426,13)
                              (PulseCore.Heap2.full_heap_pred b @x11))))
                           :qid @query.9))))
                       :qid @query.8)))
                    :qid @query.7))
                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                  (forall ((@x10 Term))
                   (! (implies
                     (HasType @x10 @x2)
                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (PulseCore.Heap2.full_hheap b (ApplyTT @x3 @x10)))
                         ;; def=PulseCore.Heap2.fsti(425,6-425,17); use=PulseCore.Heap2.fsti(425,6-425,17)
                         (=
                          @x9
                          (Prims.Mkdtuple2
                           a
                           (U_succ b)
                           @x2
                           (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x2 b a @x3)
                           @x10
                           @x11)))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,2-426,13)
                        (and
                         ;; def=PulseCore.Heap2.fsti(424,2-426,13); use=PulseCore.Heap2.fsti(424,2-426,13)
                         (forall ((@x12 Term))
                          (! (implies
                            (HasType @x12 @x2)
                            ;; def=PulseCore.Heap2.fsti(423,10-423,80); use=PulseCore.Heap2.fsti(424,2-426,13)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType
                                @x13
                                (PulseCore.Heap2.full_hheap
                                 b
                                 (PulseCore.Heap2.star b (ApplyTT @x3 @x12) @x5)))
                               ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(424,2-426,13)
                               (and
                                (implies
                                 ;; def=PulseCore.Heap2.fsti(171,39-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                 (and
                                  ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                  (Valid
                                   ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                   (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x1 @x5) @x6))
                                  ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                  (Valid
                                   ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                   (PulseCore.Heap2.full_heap_pred b @x6)))
                                 ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,73-423,75)
                                 (or
                                  label_6
                                  ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                                  (Valid
                                   ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                                   (PulseCore.Heap2.full_heap_pred b @x6))))
                                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,2-426,13)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x14
                                     (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x1 @x5)))
                                    ;; def=PulseCore.Heap2.fsti(386,7-422,27); use=PulseCore.Heap2.fsti(424,2-426,13)
                                    (= @x6 @x14)
                                    ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                    (Valid
                                     ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                     (PulseCore.Heap2.interp
                                      b
                                      (PulseCore.Heap2.star b (ApplyTT @x3 @x12) @x5)
                                      @x13))
                                    ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                    (Valid
                                     ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(424,2-426,13)
                                     (PulseCore.Heap2.full_heap_pred b @x13)))
                                   ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(423,76-423,78)
                                   (or
                                    label_7
                                    ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                                    (Valid
                                     ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(424,2-426,13)
                                     (PulseCore.Heap2.full_heap_pred b @x13))))
                                  :qid @query.14))))
                              :qid @query.13)))
                           :qid @query.12))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(424,2-426,13)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x2 b a))
                             ;; def=Prims.fst(471,24-471,25); use=PulseCore.Heap2.fsti(424,2-426,13)
                             (=
                              (Tm_abs_ae7d784497c04dd781fe6a18352063ef @x2 b a @x6 @x0 @x3 @x5)
                              @x12))
                            ;; def=PulseCore.Heap2.fsti(423,47-423,78); use=PulseCore.Heap2.fsti(426,8-426,10)
                            (and
                             (implies
                              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(426,8-426,10)
                              (Valid
                               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(426,8-426,10)
                               (PulseCore.Heap2.interp b (ApplyTT @x3 @x10) @x11))
                              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(426,8-426,10)
                              (or
                               label_8
                               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(426,8-426,10)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(426,8-426,10)
                                (PulseCore.Heap2.interp
                                 b
                                 (PulseCore.Heap2.star b (ApplyTT @x3 @x10) @x5)
                                 @x11))))
                             (let ((@lb13 @x0))
                              (ite
                               (is-PulseCore.Tags.ONLY_GHOST @lb13)
                               ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(426,8-426,10)
                               (or
                                label_9
                                ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(424,2-426,13)
                                (=
                                 (PulseCore.Heap2.concrete b @x6)
                                 (PulseCore.Heap2.concrete b @x11)))
                               (implies
                                (is-PulseCore.Tags.IMMUTABLE @lb13)
                                ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(426,8-426,10)
                                (or
                                 label_10
                                 ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(424,2-426,13)
                                 (= @x6 @x11)))))))
                           :qid @query.15))))
                       :qid @query.11)))
                    :qid @query.10))))
                :qid @query.6)))
             :qid @query.5))))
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

; QUERY ID: (PulseCore.Heap2.apply_action, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.frame_related_heaps (Universe Term Term Term Term Term Term) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; Equation for PulseCore.Heap2.frame_related_heaps
;;; Fact-ids: Name PulseCore.Heap2.frame_related_heaps; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(432,4-432,23); use=PulseCore.Heap2.fsti(432,4-432,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_imp
      (PulseCore.Heap2.interp @u0 (PulseCore.Heap2.star @u0 @x3 @x5) @x1)
      (Prims.l_and
       (PulseCore.Heap2.interp @u0 (PulseCore.Heap2.star @u0 @x4 @x5) @x2)
       (let ((@lb7 @x6))
        (ite
         (is-PulseCore.Tags.ONLY_GHOST @lb7)
         (Prims.eq2
          (U_succ @u0)
          (PulseCore.Heap.heap @u0)
          (PulseCore.Heap2.concrete @u0 @x1)
          (PulseCore.Heap2.concrete @u0 @x2))
         (ite
          (is-PulseCore.Tags.IMMUTABLE @lb7)
          (Prims.eq2 (U_succ @u0) (PulseCore.Heap2.full_heap @u0) @x1 @x2)
          Prims.l_True))))))
    :pattern ((PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_PulseCore.Heap2.frame_related_heaps))
  :named defn_equation_PulseCore.Heap2.frame_related_heaps))
; Equation for PulseCore.Heap2.frame_related_heaps
;;; Fact-ids: Name PulseCore.Heap2.frame_related_heaps; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(432,4-432,23); use=PulseCore.Heap2.fsti(432,4-432,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=PulseCore.Heap2.fsti(434,2-436,33); use=PulseCore.Heap2.fsti(434,2-436,33)
     (implies
      ;; def=PulseCore.Heap2.fsti(434,2-434,30); use=PulseCore.Heap2.fsti(434,2-434,30)
      (Valid
       ;; def=PulseCore.Heap2.fsti(434,2-434,30); use=PulseCore.Heap2.fsti(434,2-434,30)
       (PulseCore.Heap2.interp @u0 (PulseCore.Heap2.star @u0 @x3 @x5) @x1))
      ;; def=PulseCore.Heap2.fsti(435,2-436,33); use=PulseCore.Heap2.fsti(435,2-436,33)
      (and
       ;; def=PulseCore.Heap2.fsti(435,2-435,30); use=PulseCore.Heap2.fsti(435,2-435,30)
       (Valid
        ;; def=PulseCore.Heap2.fsti(435,2-435,30); use=PulseCore.Heap2.fsti(435,2-435,30)
        (PulseCore.Heap2.interp @u0 (PulseCore.Heap2.star @u0 @x4 @x5) @x2))
       (let ((@lb7 @x6))
        (ite
         (is-PulseCore.Tags.ONLY_GHOST @lb7)
         ;; def=PulseCore.Heap2.fsti(389,4-389,30); use=PulseCore.Heap2.fsti(436,2-436,22)
         (= (PulseCore.Heap2.concrete @u0 @x1) (PulseCore.Heap2.concrete @u0 @x2))
         (implies
          (is-PulseCore.Tags.IMMUTABLE @lb7)
          ;; def=PulseCore.Heap2.fsti(391,4-391,12); use=PulseCore.Heap2.fsti(436,2-436,22)
          (= @x1 @x2)))))))
    :pattern ((PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap2.frame_related_heaps))
  :named equation_PulseCore.Heap2.frame_related_heaps))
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
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.frame_related_heaps; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(432,4-432,23); use=PulseCore.Heap2.fsti(432,4-432,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.full_heap @u0))
      (HasType @x2 (PulseCore.Heap2.full_heap @u0))
      (HasType @x3 (PulseCore.Heap2.slprop @u0))
      (HasType @x4 (PulseCore.Heap2.slprop @u0))
      (HasType @x5 (PulseCore.Heap2.slprop @u0))
      (HasType @x6 PulseCore.Tags.mutability))
     (HasType (PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((PulseCore.Heap2.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap2.frame_related_heaps))
  :named typing_PulseCore.Heap2.frame_related_heaps))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (a: Type)
;   (mut: PulseCore.Tags.mutability)
;   (fp: PulseCore.Heap2.slprop)
;   (fp': (_: a -> PulseCore.Heap2.slprop))
;   (f: PulseCore.Heap2.action fp a fp')
;   (frame: PulseCore.Heap2.slprop)
;   (h0: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==>
;           PulseCore.Heap2.interp fp h0 /\ PulseCore.Heap2.interp frame h0) ==>
;         (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==> PulseCore.Heap2.interp fp h0) /\
;         (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame)).
;             h0 == any_result ==>
;             (forall (any_result: x: a & PulseCore.Heap2.full_hheap (fp' x)).
;                 f h0 == any_result ==>
;                 (forall (b: a) (b: PulseCore.Heap2.full_hheap (fp' b)).
;                     any_result == (| b, b |) ==>
;                     (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 /\
;                       PulseCore.Heap2.full_heap_pred h0 ==>
;                       PulseCore.Heap2.full_heap_pred h0) /\
;                     (forall (any_result: PulseCore.Heap2.full_hheap (PulseCore.Heap2.star fp frame))
;                       .
;                         h0 == any_result ==>
;                         PulseCore.Heap2.interp (fp' b) b /\ PulseCore.Heap2.full_heap_pred b ==>
;                         PulseCore.Heap2.full_heap_pred b))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (let (| x , h1 |) = f h0 in
;             PulseCore.Heap2.frame_related_heaps h0 h1 fp (fp' x) frame mut) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (PulseCore.Heap2.interp (PulseCore.Heap2.star fp frame) h0 ==>
;             PulseCore.Heap2.interp fp h0 /\ PulseCore.Heap2.interp frame h0) ==>
;           (forall (pure_result: Prims.unit).
;               PulseCore.Heap2.equiv fp (PulseCore.Heap2.star fp PulseCore.Heap2.emp) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let action_framing’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.Tags.mutability)
       (HasType @x2 (PulseCore.Heap2.slprop b))
       (HasType @x3 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x0 b a))
       (HasType @x4 (PulseCore.Heap2.action b a @x1 @x2 @x0 @x3))
       (HasType @x5 (PulseCore.Heap2.slprop b))
       (HasType @x6 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x2 @x5))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.Heap2.fsti(456,2-457,13); use=PulseCore.Heap2.fsti(456,2-457,13)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(456,2-457,13)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.unit)
              ;; def=PulseCore.Heap2.fsti(203,10-203,64); use=PulseCore.Heap2.fsti(456,2-457,13)
              (implies
               ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(456,2-457,13)
               (Valid
                ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(456,2-457,13)
                (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x2 @x5) @x6))
               ;; def=PulseCore.Heap2.fsti(203,38-203,62); use=PulseCore.Heap2.fsti(456,2-457,13)
               (and
                ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(456,2-457,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(456,2-457,13)
                 (PulseCore.Heap2.interp b @x2 @x6))
                ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(456,2-457,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(456,2-457,13)
                 (PulseCore.Heap2.interp b @x5 @x6)))))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(456,2-457,13)
             (and
              (implies
               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
               (Valid
                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x2 @x5) @x6))
               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(452,26-452,28)
               (or
                label_1
                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                 (PulseCore.Heap2.interp b @x2 @x6))))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(456,2-457,13)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x2 @x5)))
                  ;; def=PulseCore.Heap2.fsti(374,4-449,20); use=PulseCore.Heap2.fsti(456,2-457,13)
                  (= @x6 @x9))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(456,2-457,13)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType
                      @x10
                      (Prims.dtuple2
                       a
                       (U_succ b)
                       @x0
                       (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 b a @x3)))
                     ;; def=PulseCore.Heap2.fsti(452,10-452,28); use=PulseCore.Heap2.fsti(456,2-457,13)
                     (= (ApplyTT @x4 @x6) @x10))
                    ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                    (forall ((@x11 Term))
                     (! (implies
                       (HasType @x11 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 (PulseCore.Heap2.full_hheap b (ApplyTT @x3 @x11)))
                           ;; def=PulseCore.Heap2.fsti(452,10-452,21); use=PulseCore.Heap2.fsti(456,2-457,13)
                           (=
                            @x10
                            (Prims.Mkdtuple2
                             a
                             (U_succ b)
                             @x0
                             (Tm_abs_10b4b89001bd840deb028ddaedd05304 @x0 b a @x3)
                             @x11
                             @x12)))
                          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fsti(456,2-457,13)
                          (and
                           (implies
                            ;; def=PulseCore.Heap2.fsti(171,39-350,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                            (and
                             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                              (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x2 @x5) @x6))
                             ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                              (PulseCore.Heap2.full_heap_pred b @x6)))
                            ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(453,26-453,28)
                            (or
                             label_2
                             ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(456,2-457,13)
                             (Valid
                              ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(456,2-457,13)
                              (PulseCore.Heap2.full_heap_pred b @x6))))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fsti(456,2-457,13)
                           (forall ((@x13 Term))
                            (! (implies
                              (and
                               (HasType
                                @x13
                                (PulseCore.Heap2.full_hheap b (PulseCore.Heap2.star b @x2 @x5)))
                               ;; def=PulseCore.Heap2.fsti(432,25-449,20); use=PulseCore.Heap2.fsti(456,2-457,13)
                               (= @x6 @x13)
                               ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                                (PulseCore.Heap2.interp b (ApplyTT @x3 @x11) @x12))
                               ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(350,33-350,49); use=PulseCore.Heap2.fsti(456,2-457,13)
                                (PulseCore.Heap2.full_heap_pred b @x12)))
                              ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(453,29-453,31)
                              (or
                               label_3
                               ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(456,2-457,13)
                               (Valid
                                ;; def=PulseCore.Heap2.fsti(348,25-348,41); use=PulseCore.Heap2.fsti(456,2-457,13)
                                (PulseCore.Heap2.full_heap_pred b @x12))))
                             :qid @query.7))))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(456,2-457,13)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_4 (HasType @x8 Prims.unit))
               (let ((@lb9 (ApplyTT @x4 @x6)))
                ;; def=PulseCore.Heap2.fsti(453,6-453,52); use=PulseCore.Heap2.fsti(456,2-457,13)
                (or
                 label_5
                 ;; def=PulseCore.Heap2.fsti(453,6-453,52); use=PulseCore.Heap2.fsti(456,2-457,13)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(453,6-453,52); use=PulseCore.Heap2.fsti(456,2-457,13)
                  (PulseCore.Heap2.frame_related_heaps
                   b
                   @x6
                   (Prims.Mkdtuple2_@_2 @lb9)
                   @x2
                   (ApplyTT @x3 (Prims.Mkdtuple2_@_1 @lb9))
                   @x5
                   @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(456,2-457,13)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(456,2-457,13)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(456,2-457,13)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(456,2-457,13)
                (ApplyTT @x7 @x8)))
             :qid @query.9)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(456,2-456,13)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.unit)
              ;; def=PulseCore.Heap2.fsti(203,10-203,64); use=PulseCore.Heap2.fsti(456,2-456,13)
              (implies
               ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(456,2-456,13)
               (Valid
                ;; def=PulseCore.Heap2.fsti(203,12-203,33); use=PulseCore.Heap2.fsti(456,2-456,13)
                (PulseCore.Heap2.interp b (PulseCore.Heap2.star b @x2 @x5) @x6))
               ;; def=PulseCore.Heap2.fsti(203,38-203,62); use=PulseCore.Heap2.fsti(456,2-456,13)
               (and
                ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(456,2-456,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(203,38-203,48); use=PulseCore.Heap2.fsti(456,2-456,13)
                 (PulseCore.Heap2.interp b @x2 @x6))
                ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(456,2-456,13)
                (Valid
                 ;; def=PulseCore.Heap2.fsti(203,52-203,62); use=PulseCore.Heap2.fsti(456,2-456,13)
                 (PulseCore.Heap2.interp b @x5 @x6)))))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap2.fsti(457,2-457,10)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 Prims.unit)
                 ;; def=PulseCore.Heap2.fsti(215,10-215,36); use=PulseCore.Heap2.fsti(457,2-457,10)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(215,10-215,36); use=PulseCore.Heap2.fsti(457,2-457,10)
                  (PulseCore.Heap2.equiv b @x2 (PulseCore.Heap2.star b @x2 (PulseCore.Heap2.emp b)))))
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(457,2-457,10)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap2.fsti(457,2-457,10)
                 (ApplyTT @x7 @x9)))
               :qid @query.11)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Heap2.action_framing, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap.core_ref () Term)
(declare-fun PulseCore.Heap.full_hheap (Universe Term) Term)
(declare-fun PulseCore.Heap.h_exists (Universe Universe Term Term) Term)
(declare-fun PulseCore.Heap.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap.hheap (Universe Term) Term)
(declare-fun PulseCore.Heap.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap.of_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap.of_slprop@tok (Universe) Term)
(declare-fun PulseCore.Heap.ptr (Universe Term Term Term) Term)
(declare-fun PulseCore.Heap.pts_to (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.pts_to@tok (Universe) Term)
(declare-fun PulseCore.Heap.ref (Universe Term Term) Term)
(declare-fun PulseCore.Heap.sel (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.sel_v (Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Heap.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.core_ref () Term)
(declare-fun PulseCore.Heap2.get (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.h_exists (Universe Universe Term Term) Term)
(declare-fun PulseCore.Heap2.lift (Universe Term) Term)
(declare-fun PulseCore.Heap2.llift (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.ptr (Universe Term Term Term) Term)
(declare-fun PulseCore.Heap2.pts_to (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap2.pts_to@tok (Universe) Term)
(declare-fun PulseCore.Heap2.ref (Universe Term Term) Term)
(declare-fun Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff (Universe Term Term) Term)
(declare-fun Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae (Universe Term) Term)
(declare-fun Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 (Universe Universe Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 (Universe Term Term) Term)
(declare-fun Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 (Term Universe Universe Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; f: slprop -> a_heap_prop
(declare-fun Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 (Universe) Term)
; r: ref a pcm -> v: a -> slprop
(declare-fun Tm_arrow_84f70be69b35cd994629105d22deef5f (Universe) Term)
; _: heap -> Prims.prop
(declare-fun Tm_arrow_89c3c0ec52f454f058805668bfef6aed (Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ada200d99071a6efc8d933c91b58b623 (Term Universe Universe) Term)
; r: ref a pcm -> v: a -> slprop
(declare-fun Tm_arrow_ebd8a5fc5d74e385f17387289093487e (Universe) Term)
(declare-fun Tm_refine_1879502cd153d2bb8838cf8e6baccd33 (Universe Term) Term)
(declare-fun Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 (Universe Term) Term)
(declare-fun Tm_refine_41e3bfe90393d5f3601eb3f8abf731db (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_f12c85a454095668d79ddceb173771c5 (Universe) Term)
(declare-fun Tm_refine_fc306130bd395973e91f08919f8e5503 (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
  :named @kick_partial_app_1a06553f91865bb843a93bf80dfb244d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap2.ptr; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap2.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_1f52c02685e489c9cc004fa2eceff6c6))
  :named @kick_partial_app_1f52c02685e489c9cc004fa2eceff6c6))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.upd_action; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.ptr; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_a758557d6736ba37e0dc34c4d078b8b6))
  :named @kick_partial_app_a758557d6736ba37e0dc34c4d078b8b6))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.select_refine; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
  :named @kick_partial_app_e75b4260aba9d821ad83dad6f04acda1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap2.llift; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.of_slprop @u0 @x1) (ApplyTT (PulseCore.Heap.of_slprop@tok @u0) @x1))
    :pattern ((PulseCore.Heap.of_slprop @u0 @x1))
    :qid @kick_partial_app_f8d527b7d7edcea43f4012fac888b867))
  :named @kick_partial_app_f8d527b7d7edcea43f4012fac888b867))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ebd8a5fc5d74e385f17387289093487e @u1))
     (and
      ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap2.ref @u1 @x2 @x3))
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Heap2.slprop @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e.2))
      ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e.3))
      ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap2.ref @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ebd8a5fc5d74e385f17387289093487e @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e))
  :named PulseCore.Heap2_interpretation_Tm_arrow_ebd8a5fc5d74e385f17387289093487e))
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
; interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84f70be69b35cd994629105d22deef5f @u1))
     (and
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap.ref @u1 @x2 @x3))
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Heap.slprop @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.2))
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.3))
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap.ref @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84f70be69b35cd994629105d22deef5f @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f))
  :named PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f))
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
; interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623
;;; Fact-ids: Name PulseCore.Heap.h_exists; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(217,16-218,35); use=PulseCore.Heap.fsti(218,20-218,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap.fsti(217,16-218,35); use=PulseCore.Heap.fsti(218,20-218,35)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (PulseCore.Heap.slprop @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x1 @u2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
  :named PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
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
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; Equation for PulseCore.Heap.a_heap_prop
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap.a_heap_prop @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid equation_PulseCore.Heap.a_heap_prop))
  :named equation_PulseCore.Heap.a_heap_prop))
; Equation for PulseCore.Heap.full_hheap
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,4-387,14); use=PulseCore.Heap.fsti(387,4-387,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.full_hheap @u0 @x1) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1))
    :pattern ((PulseCore.Heap.full_hheap @u0 @x1))
    :qid equation_PulseCore.Heap.full_hheap))
  :named equation_PulseCore.Heap.full_hheap))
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
; Equation for PulseCore.Heap.hheap
;;; Fact-ids: Name PulseCore.Heap.hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(190,4-190,9); use=PulseCore.Heap.fsti(190,4-190,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.hheap @u0 @x1) (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u0 @x1))
    :pattern ((PulseCore.Heap.hheap @u0 @x1))
    :qid equation_PulseCore.Heap.hheap))
  :named equation_PulseCore.Heap.hheap))
; Equation for PulseCore.Heap.ptr
;;; Fact-ids: Name PulseCore.Heap.ptr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(279,4-279,7); use=PulseCore.Heap.fsti(279,4-279,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Heap.ptr @u0 @x1 @x2 @x3)
     (PulseCore.Heap.h_exists
      @u0
      @u0
      @x1
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3)))
    :pattern ((PulseCore.Heap.ptr @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Heap.ptr))
  :named equation_PulseCore.Heap.ptr))
; Equation for PulseCore.Heap.ref
;;; Fact-ids: Name PulseCore.Heap.ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,4-67,7); use=PulseCore.Heap.fsti(67,4-67,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap.ref @u0 @x1 @x2) PulseCore.Heap.core_ref)
    :pattern ((PulseCore.Heap.ref @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.ref))
  :named equation_PulseCore.Heap.ref))
; Equation for PulseCore.Heap2.core_ref
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (= PulseCore.Heap2.core_ref PulseCore.Heap.core_ref) :named equation_PulseCore.Heap2.core_ref))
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
; Equation for PulseCore.Heap2.h_exists
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,4-109,12); use=PulseCore.Heap2.fst(109,4-109,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Heap2.h_exists @u0 @u1 @x2 @x3)
     (PulseCore.Heap2.as_slprop @u1 (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u1 @u0 @x2 @x3)))
    :pattern ((PulseCore.Heap2.h_exists @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.Heap2.h_exists))
  :named equation_PulseCore.Heap2.h_exists))
; Equation for PulseCore.Heap2.lift
;;; Fact-ids: Name PulseCore.Heap2.lift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(100,4-100,8); use=PulseCore.Heap2.fst(100,4-100,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap2.lift @u0 @x1) (PulseCore.Heap2.llift @u0 PulseCore.Tags.CONCRETE@tok @x1))
    :pattern ((PulseCore.Heap2.lift @u0 @x1))
    :qid equation_PulseCore.Heap2.lift))
  :named equation_PulseCore.Heap2.lift))
; Equation for PulseCore.Heap2.llift
;;; Fact-ids: Name PulseCore.Heap2.llift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(98,4-98,9); use=PulseCore.Heap2.fst(98,4-98,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap2.llift @u0 @x1 @x2)
     (PulseCore.Heap2.as_slprop @u0 (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u0 @x2 @x1)))
    :pattern ((PulseCore.Heap2.llift @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.llift))
  :named equation_PulseCore.Heap2.llift))
; Equation for PulseCore.Heap2.ptr
;;; Fact-ids: Name PulseCore.Heap2.ptr; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(237,4-237,7); use=PulseCore.Heap2.fsti(237,4-237,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Heap2.ptr @u0 @x1 @x2 @x3)
     (PulseCore.Heap2.h_exists
      @u0
      @u0
      @x1
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap2.pts_to@tok @u0) @x1) @x2) @x3)))
    :pattern ((PulseCore.Heap2.ptr @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Heap2.ptr))
  :named equation_PulseCore.Heap2.ptr))
; Equation for PulseCore.Heap2.pts_to
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(101,4-101,10); use=PulseCore.Heap2.fst(101,4-101,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4)
     (PulseCore.Heap2.lift @u0 (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Heap2.pts_to))
  :named equation_PulseCore.Heap2.pts_to))
; Equation for PulseCore.Heap2.ref
;;; Fact-ids: Name PulseCore.Heap2.ref; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(58,4-58,7); use=PulseCore.Heap2.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap2.ref @u0 @x1 @x2) PulseCore.Heap2.core_ref)
    :pattern ((PulseCore.Heap2.ref @u0 @x1 @x2))
    :qid equation_PulseCore.Heap2.ref))
  :named equation_PulseCore.Heap2.ref))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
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
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap.core_ref))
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
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(212,4-212,10); use=PulseCore.Heap.fsti(212,4-212,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.pts_to@tok @u0) (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0))
    :pattern ((PulseCore.Heap.pts_to@tok @u0))
    :qid function_token_typing_PulseCore.Heap.pts_to))
  :named function_token_typing_PulseCore.Heap.pts_to))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(162,4-162,10); use=PulseCore.Heap.fsti(162,4-162,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid function_token_typing_PulseCore.Heap.slprop))
  :named function_token_typing_PulseCore.Heap.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap2.core_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(101,4-101,10); use=PulseCore.Heap2.fst(101,4-101,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.pts_to@tok @u0) (Tm_arrow_ebd8a5fc5d74e385f17387289093487e @u0))
    :pattern ((PulseCore.Heap2.pts_to@tok @u0))
    :qid function_token_typing_PulseCore.Heap2.pts_to))
  :named function_token_typing_PulseCore.Heap2.pts_to))
; haseq for Tm_refine_1879502cd153d2bb8838cf8e6baccd33
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (PulseCore.Heap.hheap @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1))))
    :qid haseqTm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named haseqTm_refine_1879502cd153d2bb8838cf8e6baccd33))
; haseq for Tm_refine_41e3bfe90393d5f3601eb3f8abf731db
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap.fsti(474,4-477,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_41e3bfe90393d5f3601eb3f8abf731db))
  :named haseqTm_refine_41e3bfe90393d5f3601eb3f8abf731db))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
; interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff
;;; Fact-ids: Name PulseCore.Heap2.llift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(99,22-99,45); use=PulseCore.Heap2.fst(99,22-99,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u1 @x2 @x3) @x0)
     (ApplyTT (ApplyTT (PulseCore.Heap.of_slprop@tok @u1) @x2) (PulseCore.Heap2.get @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
  :named interpretation_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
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
; interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u1 @u2 @x3 @x4) @x0)
     (Prims.l_Exists @u2 @x3 (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x3 @u2 @u1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
  :named interpretation_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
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
; interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u2 @u3 @x4 @x5) @x0)
     (PulseCore.Heap2.interp @u3 (ApplyTT @x4 @x0) @x5))
    :pattern ((ApplyTT (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
  :named interpretation_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50
;;; Fact-ids: Name PulseCore.Heap.of_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(173,17-173,46); use=PulseCore.Heap.fsti(173,17-173,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
  :named kinding_Tm_arrow_7e12aa574ba66c3c5afcafe3b5874b50))
; kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,15-212,66)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f))
  :named kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f))
; kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
  :named kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
; kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623
;;; Fact-ids: Name PulseCore.Heap.h_exists; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(217,16-218,35); use=PulseCore.Heap.fsti(218,20-218,35)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x0 @u1 @u2)
     (Tm_type (U_max (U_succ @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x0 @u1 @u2)
       (Tm_type (U_max (U_succ @u1) @u2))))
    :qid kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
  :named kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
; kinding_Tm_arrow_ebd8a5fc5d74e385f17387289093487e
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(58,26-193,66); use=PulseCore.Heap2.fsti(193,51-193,52)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ebd8a5fc5d74e385f17387289093487e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_ebd8a5fc5d74e385f17387289093487e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_ebd8a5fc5d74e385f17387289093487e))
  :named kinding_Tm_arrow_ebd8a5fc5d74e385f17387289093487e))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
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
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.hheap @u2 @x3))
      ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(387,33-387,49)
      (Valid
       ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(387,33-387,49)
       (PulseCore.Heap.full_heap_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named refinement_interpretation_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.hprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(185,11-185,34); use=PulseCore.Heap.fsti(185,11-185,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(185,20-185,32); use=PulseCore.Heap.fsti(185,20-185,32)
      (Valid
       ;; def=PulseCore.Heap.fsti(185,20-185,32); use=PulseCore.Heap.fsti(185,20-185,32)
       (PulseCore.Heap.interp @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1b732c4beb09d56c1bc21f3669392fe2))
  :named refinement_interpretation_Tm_refine_1b732c4beb09d56c1bc21f3669392fe2))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap.fsti(474,4-477,25)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap.fsti(474,10-474,29)
      (Valid
       ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap.fsti(474,10-474,29)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))
      ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap.fsti(475,10-475,23)
      (Valid
       ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap.fsti(475,10-475,23)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap.fsti(476,10-476,26)
      (Valid
       ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap.fsti(476,10-476,26)
       (PulseCore.Heap.interp @u2 (PulseCore.Heap.ptr @u2 @x3 @x4 @x6) @x7))
      ;; def=PulseCore.Heap.fsti(477,10-477,23); use=PulseCore.Heap.fsti(477,10-477,23)
      (= @x1 (PulseCore.Heap.sel @u2 @x3 @x4 @x6 @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_41e3bfe90393d5f3601eb3f8abf731db))
  :named refinement_interpretation_Tm_refine_41e3bfe90393d5f3601eb3f8abf731db))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named refinement_kinding_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap.fsti(474,4-477,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_41e3bfe90393d5f3601eb3f8abf731db))
  :named refinement_kinding_Tm_refine_41e3bfe90393d5f3601eb3f8abf731db))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(212,4-212,10); use=PulseCore.Heap.fsti(212,4-212,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Heap.fsti(212,4-212,10); use=PulseCore.Heap.fsti(212,4-212,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Heap.pts_to.1))
    :pattern ((PulseCore.Heap.pts_to@tok @u0))
    :qid token_correspondence_PulseCore.Heap.pts_to))
  :named token_correspondence_PulseCore.Heap.pts_to))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(101,4-101,10); use=PulseCore.Heap2.fst(101,4-101,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Heap2.fst(101,4-101,10); use=PulseCore.Heap2.fst(101,4-101,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap2.pts_to@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap2.pts_to@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Heap2.pts_to.1))
    :pattern ((PulseCore.Heap2.pts_to@tok @u0))
    :qid token_correspondence_PulseCore.Heap2.pts_to))
  :named token_correspondence_PulseCore.Heap2.pts_to))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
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
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.core_ref (Tm_type U_zero)) :named typing_PulseCore.Heap.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,4-387,14); use=PulseCore.Heap.fsti(387,4-387,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap.full_hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap.full_hheap @u0 @x1))
    :qid typing_PulseCore.Heap.full_hheap))
  :named typing_PulseCore.Heap.full_hheap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.h_exists; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(217,4-217,12); use=PulseCore.Heap.fsti(217,4-217,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x2 @u1 @u0)))
     (HasType (PulseCore.Heap.h_exists @u0 @u1 @x2 @x3) (PulseCore.Heap.slprop @u1)))
    :pattern ((PulseCore.Heap.h_exists @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.Heap.h_exists))
  :named typing_PulseCore.Heap.h_exists))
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
;;; Fact-ids: Name PulseCore.Heap.hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(190,4-190,9); use=PulseCore.Heap.fsti(190,4-190,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap.hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap.hheap @u0 @x1))
    :qid typing_PulseCore.Heap.hheap))
  :named typing_PulseCore.Heap.hheap))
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
;;; Fact-ids: Name PulseCore.Heap.ptr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(279,4-279,7); use=PulseCore.Heap.fsti(279,4-279,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap.ref @u0 @x1 @x2)))
     (HasType (PulseCore.Heap.ptr @u0 @x1 @x2 @x3) (PulseCore.Heap.slprop @u0)))
    :pattern ((PulseCore.Heap.ptr @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Heap.ptr))
  :named typing_PulseCore.Heap.ptr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(212,4-212,10); use=PulseCore.Heap.fsti(212,4-212,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap.ref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4) (PulseCore.Heap.slprop @u0)))
    :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap.pts_to))
  :named typing_PulseCore.Heap.pts_to))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,4-67,7); use=PulseCore.Heap.fsti(67,4-67,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (PulseCore.Heap.ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((PulseCore.Heap.ref @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.ref))
  :named typing_PulseCore.Heap.ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.sel; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(469,4-469,7); use=PulseCore.Heap.fsti(469,4-469,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap.ref @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Heap.full_hheap @u0 (PulseCore.Heap.ptr @u0 @x1 @x2 @x3))))
     (HasType (PulseCore.Heap.sel @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((PulseCore.Heap.sel @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap.sel))
  :named typing_PulseCore.Heap.sel))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(472,4-472,9); use=PulseCore.Heap.fsti(472,4-472,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap.ref @u0 @x1 @x2))
      (HasType @x4 (FStar.Ghost.erased @u0 @x1))
      (HasType
       @x5
       (PulseCore.Heap.full_hheap
        @u0
        (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 (FStar.Ghost.reveal @u0 @x1 @x4)))))
     (HasType
      (PulseCore.Heap.sel_v @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_refine_41e3bfe90393d5f3601eb3f8abf731db @u0 @x1 @x2 @x4 @x3 @x5)))
    :pattern ((PulseCore.Heap.sel_v @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Heap.sel_v))
  :named typing_PulseCore.Heap.sel_v))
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
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero)) :named typing_PulseCore.Heap2.core_ref))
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
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,4-109,12); use=PulseCore.Heap2.fst(109,4-109,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_ee4dc715d90d193b4f0c1b5878168cf1 @x2 @u1 @u0)))
     (HasType (PulseCore.Heap2.h_exists @u0 @u1 @x2 @x3) (PulseCore.Heap2.slprop @u1)))
    :pattern ((PulseCore.Heap2.h_exists @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.Heap2.h_exists))
  :named typing_PulseCore.Heap2.h_exists))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.lift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(100,4-100,8); use=PulseCore.Heap2.fst(100,4-100,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap2.lift @u0 @x1) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.lift @u0 @x1))
    :qid typing_PulseCore.Heap2.lift))
  :named typing_PulseCore.Heap2.lift))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.llift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(98,4-98,9); use=PulseCore.Heap2.fst(98,4-98,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 PulseCore.Tags.tag) (HasType @x2 (PulseCore.Heap.slprop @u0)))
     (HasType (PulseCore.Heap2.llift @u0 @x1 @x2) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.llift @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.llift))
  :named typing_PulseCore.Heap2.llift))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.ptr; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(237,4-237,7); use=PulseCore.Heap2.fsti(237,4-237,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap2.ref @u0 @x1 @x2)))
     (HasType (PulseCore.Heap2.ptr @u0 @x1 @x2 @x3) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.ptr @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Heap2.ptr))
  :named typing_PulseCore.Heap2.ptr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.pts_to; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(101,4-101,10); use=PulseCore.Heap2.fst(101,4-101,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap2.ref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap2.pts_to))
  :named typing_PulseCore.Heap2.pts_to))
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
; typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff
;;; Fact-ids: Name PulseCore.Heap2.llift; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(99,22-99,45); use=PulseCore.Heap2.fst(99,22-99,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u0 @x1 @x2)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff @u0 @x1 @x2))
    :qid typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
  :named typing_Tm_abs_2056a0871c62cc2ac4fc1e0332d1e0ff))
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
; typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u0 @u1 @x2 @x3)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
  :named typing_Tm_abs_82be9a8b62eed9d11d4a2a09a50cd779))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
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
; typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0
;;; Fact-ids: Name PulseCore.Heap2.h_exists; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fst(109,40-109,68); use=PulseCore.Heap2.fst(109,40-109,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
  :named typing_Tm_abs_c3a4d2fe69db989ccbfa8bee7fcbf3c0))
(push) ;; push{1
; universe local constant
(declare-fun h () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_1cd6a89edd27909a501197715f7b5a18 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap2.fst(212,3-213,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1cd6a89edd27909a501197715f7b5a18))
  :named refinement_kinding_Tm_refine_1cd6a89edd27909a501197715f7b5a18))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap2.fst(212,3-213,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(212,3-213,5)
      (Valid
       ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(212,3-213,5)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))
      ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(212,3-213,5)
      (Valid
       ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(212,3-213,5)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(212,3-213,5)
      (Valid
       ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(212,3-213,5)
       (PulseCore.Heap.interp
        @u2
        (PulseCore.Heap.ptr @u2 @x3 @x4 @x6)
        (PulseCore.Heap2.__proj__Mkheap__item__concrete @u2 @x7)))
      ;; def=PulseCore.Heap.fsti(477,10-477,23); use=PulseCore.Heap2.fst(212,3-213,5)
      (=
       @x1
       (PulseCore.Heap.sel @u2 @x3 @x4 @x6 (PulseCore.Heap2.__proj__Mkheap__item__concrete @u2 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_1cd6a89edd27909a501197715f7b5a18))
  :named refinement_interpretation_Tm_refine_1cd6a89edd27909a501197715f7b5a18))
; haseq for Tm_refine_1cd6a89edd27909a501197715f7b5a18
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(474,4-477,25); use=PulseCore.Heap2.fst(212,3-213,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1cd6a89edd27909a501197715f7b5a18 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_1cd6a89edd27909a501197715f7b5a18))
  :named haseqTm_refine_1cd6a89edd27909a501197715f7b5a18))


; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Heap2.ref a pcm)
;   (v: FStar.Ghost.erased a)
;   (m: PulseCore.Heap2.full_hheap (PulseCore.Heap2.pts_to r v)).
;   (* - Could not prove post-condition *)
;   (forall (v': a).
;       FStar.PCM.compatible pcm v v' /\ pcm.refine v' /\
;       PulseCore.Heap.interp (PulseCore.Heap.ptr r) m.concrete ==>
;       PulseCore.Heap.interp (PulseCore.Heap.ptr r) m.concrete /\
;       PulseCore.Heap.full_heap_pred m.concrete) /\
;   PulseCore.Heap.interp (PulseCore.Heap.pts_to r v) m.concrete /\
;   PulseCore.Heap.full_heap_pred m.concrete /\
;   (forall (return_val: PulseCore.Heap.full_hheap (PulseCore.Heap.pts_to r v)).
;       return_val == m.concrete ==>
;       (forall (any_result:
;           v':
;           a
;             { FStar.PCM.compatible pcm v v' /\ pcm.refine v' /\
;               PulseCore.Heap.interp (PulseCore.Heap.ptr r) m.concrete /\
;               v' == PulseCore.Heap.sel r m.concrete }).
;           PulseCore.Heap.sel_v r v m.concrete == any_result ==>
;           FStar.PCM.compatible pcm v any_result /\ pcm.refine any_result /\
;           PulseCore.Heap.interp (PulseCore.Heap.ptr r) m.concrete /\
;           any_result == PulseCore.Heap.sel r m.concrete ==>
;           FStar.PCM.compatible pcm v any_result /\ pcm.refine any_result /\
;           PulseCore.Heap2.interp (PulseCore.Heap2.ptr r) m))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_v'’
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
       (HasType @x0 (Tm_type h))
       (HasType @x1 (FStar.PCM.pcm h @x0))
       (HasType @x2 (PulseCore.Heap2.ref h @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased h @x0))
       (HasType
        @x4
        (PulseCore.Heap2.full_hheap
         h
         (PulseCore.Heap2.pts_to h @x0 @x1 @x2 (FStar.Ghost.reveal h @x0 @x3)))))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap2.fst(212,3-213,5)
      (and
       ;; def=PulseCore.Heap2.fst(212,3-213,5); use=PulseCore.Heap2.fst(212,3-213,5)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 @x0)
           ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(212,14-212,19)
           (Valid
            ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(212,14-212,19)
            (FStar.PCM.compatible h @x0 @x1 (FStar.Ghost.reveal h @x0 @x3) @x5))
           ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(212,14-212,19)
           (Valid
            ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(212,14-212,19)
            (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok h) @x0) @x1) @x5))
           ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(212,14-212,19)
           (Valid
            ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(212,14-212,19)
            (PulseCore.Heap.interp
             h
             (PulseCore.Heap.ptr h @x0 @x1 @x2)
             (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))
          ;; def=PulseCore.Heap.fsti(190,39-387,49); use=PulseCore.Heap2.fst(212,14-212,19)
          (and
           ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,14-212,19)
           (or
            label_1
            ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,14-212,19)
            (Valid
             ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,14-212,19)
             (PulseCore.Heap.interp
              h
              (PulseCore.Heap.ptr h @x0 @x1 @x2)
              (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))
           ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,14-212,19)
           (or
            label_2
            ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,14-212,19)
            (Valid
             ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,14-212,19)
             (PulseCore.Heap.full_heap_pred h (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))))
         :qid @query.1))
       ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,32-212,42)
       (or
        label_3
        ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,32-212,42)
        (Valid
         ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap2.fst(212,32-212,42)
         (PulseCore.Heap.interp
          h
          (PulseCore.Heap.pts_to h @x0 @x1 @x2 (FStar.Ghost.reveal h @x0 @x3))
          (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))
       ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,32-212,42)
       (or
        label_4
        ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,32-212,42)
        (Valid
         ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap2.fst(212,32-212,42)
         (PulseCore.Heap.full_heap_pred h (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))
       ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap2.fst(212,3-213,5)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType
            @x5
            (PulseCore.Heap.full_hheap
             h
             (PulseCore.Heap.pts_to h @x0 @x1 @x2 (FStar.Ghost.reveal h @x0 @x3))))
           ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap2.fst(212,3-213,5)
           (= @x5 (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap2.fst(212,3-213,5)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_1cd6a89edd27909a501197715f7b5a18 h @x0 @x1 @x3 @x2 @x4))
              ;; def=PulseCore.Heap2.fst(212,8-212,42); use=PulseCore.Heap2.fst(212,8-212,42)
              (=
               (PulseCore.Heap.sel_v
                h
                @x0
                @x1
                @x2
                @x3
                (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))
               @x6)
              ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(213,4-213,5)
              (Valid
               ;; def=PulseCore.Heap.fsti(474,10-474,29); use=PulseCore.Heap2.fst(213,4-213,5)
               (FStar.PCM.compatible h @x0 @x1 (FStar.Ghost.reveal h @x0 @x3) @x6))
              ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(213,4-213,5)
              (Valid
               ;; def=PulseCore.Heap.fsti(475,10-475,23); use=PulseCore.Heap2.fst(213,4-213,5)
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok h) @x0) @x1)
                @x6))
              ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(213,4-213,5)
              (Valid
               ;; def=PulseCore.Heap.fsti(476,10-476,26); use=PulseCore.Heap2.fst(213,4-213,5)
               (PulseCore.Heap.interp
                h
                (PulseCore.Heap.ptr h @x0 @x1 @x2)
                (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4)))
              ;; def=PulseCore.Heap.fsti(477,10-477,23); use=PulseCore.Heap2.fst(213,4-213,5)
              (=
               @x6
               (PulseCore.Heap.sel
                h
                @x0
                @x1
                @x2
                (PulseCore.Heap2.__proj__Mkheap__item__concrete h @x4))))
             ;; def=PulseCore.Heap2.fst(207,10-209,26); use=PulseCore.Heap2.fst(213,4-213,5)
             (and
              ;; def=PulseCore.Heap2.fst(207,10-207,29); use=PulseCore.Heap2.fst(213,4-213,5)
              (or
               label_5
               ;; def=PulseCore.Heap2.fst(207,10-207,29); use=PulseCore.Heap2.fst(213,4-213,5)
               (Valid
                ;; def=PulseCore.Heap2.fst(207,10-207,29); use=PulseCore.Heap2.fst(213,4-213,5)
                (FStar.PCM.compatible h @x0 @x1 (FStar.Ghost.reveal h @x0 @x3) @x6)))
              ;; def=PulseCore.Heap2.fst(208,10-208,23); use=PulseCore.Heap2.fst(213,4-213,5)
              (or
               label_6
               ;; def=PulseCore.Heap2.fst(208,10-208,23); use=PulseCore.Heap2.fst(213,4-213,5)
               (Valid
                ;; def=PulseCore.Heap2.fst(208,10-208,23); use=PulseCore.Heap2.fst(213,4-213,5)
                (ApplyTT
                 (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok h) @x0) @x1)
                 @x6)))
              ;; def=PulseCore.Heap2.fst(209,10-209,26); use=PulseCore.Heap2.fst(213,4-213,5)
              (or
               label_7
               ;; def=PulseCore.Heap2.fst(209,10-209,26); use=PulseCore.Heap2.fst(213,4-213,5)
               (Valid
                ;; def=PulseCore.Heap2.fst(209,10-209,26); use=PulseCore.Heap2.fst(213,4-213,5)
                (PulseCore.Heap2.interp h (PulseCore.Heap2.ptr h @x0 @x1 @x2) @x4)))))
            :qid @query.3)))
         :qid @query.2))))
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

; QUERY ID: (PulseCore.Heap2.sel_v', 1)
; STATUS: unsat
