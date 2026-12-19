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

(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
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
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.BaseHeapSig.is_ghost_action (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.is_ghost_action@tok (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap.heap (Universe) Term)
(declare-fun PulseCore.Heap2.concrete (Universe Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.MemoryAlt.is_ghost_action (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.is_ghost_action@tok (Universe) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; h0: heap -> h1: heap -> Prims.prop
(declare-fun Tm_arrow_cb7007376139b75f2a9419f6ce955369 (Universe) Term)
; m0: mem -> m1: mem -> prop
(declare-fun Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 (Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
; interpretation_Tm_arrow_cb7007376139b75f2a9419f6ce955369
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(75,20-75,36); use=PulseCore.Heap2.fsti(75,20-75,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cb7007376139b75f2a9419f6ce955369 @u1))
     (and
      ;; def=PulseCore.Heap2.fsti(75,20-75,36); use=PulseCore.Heap2.fsti(75,20-75,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (PulseCore.Heap2.heap @u1)) (HasType @x3 (PulseCore.Heap2.heap @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_cb7007376139b75f2a9419f6ce955369.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap2.fsti(75,20-75,36); use=PulseCore.Heap2.fsti(75,20-75,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap2.heap @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap2_interpretation_Tm_arrow_cb7007376139b75f2a9419f6ce955369.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cb7007376139b75f2a9419f6ce955369 @u1)))
    :qid PulseCore.Heap2_interpretation_Tm_arrow_cb7007376139b75f2a9419f6ce955369))
  :named PulseCore.Heap2_interpretation_Tm_arrow_cb7007376139b75f2a9419f6ce955369))
; interpretation_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,27-28,42); use=PulseCore.MemoryAlt.fsti(28,27-28,42)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 @u1))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(28,27-28,42); use=PulseCore.MemoryAlt.fsti(28,27-28,42)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (PulseCore.MemoryAlt.mem @u1))
          (HasType @x3 (PulseCore.MemoryAlt.mem @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053.1))
      (IsTotFun @x0)
      ;; def=PulseCore.MemoryAlt.fsti(28,27-28,42); use=PulseCore.MemoryAlt.fsti(28,27-28,42)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.MemoryAlt.mem @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 @u1)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for PulseCore.BaseHeapSig.is_ghost_action
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(31,4-31,19); use=PulseCore.BaseHeapSig.fsti(31,4-31,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2)
     (Prims.eq2
      (U_succ @u0)
      (PulseCore.Heap.heap @u0)
      (PulseCore.Heap2.concrete @u0 @x1)
      (PulseCore.Heap2.concrete @u0 @x2)))
    :pattern ((PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.is_ghost_action))
  :named equation_PulseCore.BaseHeapSig.is_ghost_action))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; Equation for PulseCore.MemoryAlt.is_ghost_action
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,4-28,19); use=PulseCore.MemoryAlt.fsti(28,4-28,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2)
     (PulseCore.BaseHeapSig.is_ghost_action (U_succ (U_succ (U_succ @u0))) @x1 @x2))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.is_ghost_action))
  :named equation_PulseCore.MemoryAlt.is_ghost_action))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(31,4-31,19); use=PulseCore.BaseHeapSig.fsti(31,4-31,19)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.BaseHeapSig.is_ghost_action@tok @u0)
     (Tm_arrow_cb7007376139b75f2a9419f6ce955369 @u0))
    :pattern ((PulseCore.BaseHeapSig.is_ghost_action@tok @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.is_ghost_action))
  :named function_token_typing_PulseCore.BaseHeapSig.is_ghost_action))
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
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid function_token_typing_PulseCore.Heap.heap))
  :named function_token_typing_PulseCore.Heap.heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid function_token_typing_PulseCore.Heap2.heap))
  :named function_token_typing_PulseCore.Heap2.heap))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,4-28,19); use=PulseCore.MemoryAlt.fsti(28,4-28,19)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.MemoryAlt.is_ghost_action@tok @u0)
     (Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 @u0))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action@tok @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.is_ghost_action))
  :named function_token_typing_PulseCore.MemoryAlt.is_ghost_action))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.mem))
  :named function_token_typing_PulseCore.MemoryAlt.mem))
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
; kinding_Tm_arrow_cb7007376139b75f2a9419f6ce955369
;;; Fact-ids: Name PulseCore.Heap2.disjoint; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(75,20-75,36); use=PulseCore.Heap2.fsti(75,20-75,36)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cb7007376139b75f2a9419f6ce955369 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_cb7007376139b75f2a9419f6ce955369 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_cb7007376139b75f2a9419f6ce955369))
  :named kinding_Tm_arrow_cb7007376139b75f2a9419f6ce955369))
; kinding_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,27-28,42); use=PulseCore.MemoryAlt.fsti(28,27-28,42)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern
     ((HasType
       (Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053 @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ @u0)))))))
    :qid kinding_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053))
  :named kinding_Tm_arrow_dd78786c054bbf8c4dccfc4d2a754053))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(31,4-31,19); use=PulseCore.BaseHeapSig.fsti(31,4-31,19)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.BaseHeapSig.fsti(31,4-31,19); use=PulseCore.BaseHeapSig.fsti(31,4-31,19)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.is_ghost_action@tok @u0) @x1) @x2)
       (PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.BaseHeapSig.is_ghost_action@tok @u0) @x1) @x2))
      :pattern ((PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.BaseHeapSig.is_ghost_action.1))
    :pattern ((PulseCore.BaseHeapSig.is_ghost_action@tok @u0))
    :qid token_correspondence_PulseCore.BaseHeapSig.is_ghost_action))
  :named token_correspondence_PulseCore.BaseHeapSig.is_ghost_action))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,4-28,19); use=PulseCore.MemoryAlt.fsti(28,4-28,19)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.MemoryAlt.fsti(28,4-28,19); use=PulseCore.MemoryAlt.fsti(28,4-28,19)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.MemoryAlt.is_ghost_action@tok @u0) @x1) @x2)
       (PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.MemoryAlt.is_ghost_action@tok @u0) @x1) @x2))
      :pattern ((PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.MemoryAlt.is_ghost_action.1))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action@tok @u0))
    :qid token_correspondence_PulseCore.MemoryAlt.is_ghost_action))
  :named token_correspondence_PulseCore.MemoryAlt.is_ghost_action))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(31,4-31,19); use=PulseCore.BaseHeapSig.fsti(31,4-31,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap2.heap @u0)) (HasType @x2 (PulseCore.Heap2.heap @u0)))
     (HasType (PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2))
    :qid typing_PulseCore.BaseHeapSig.is_ghost_action))
  :named typing_PulseCore.BaseHeapSig.is_ghost_action))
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
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid typing_PulseCore.Heap.heap))
  :named typing_PulseCore.Heap.heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.concrete; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(43,4-43,12); use=PulseCore.Heap2.fsti(43,4-43,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.Heap2.concrete @u0 @x1) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap2.concrete @u0 @x1))
    :qid typing_PulseCore.Heap2.concrete))
  :named typing_PulseCore.Heap2.concrete))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid typing_PulseCore.Heap2.heap))
  :named typing_PulseCore.Heap2.heap))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.is_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(28,4-28,19); use=PulseCore.MemoryAlt.fsti(28,4-28,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.MemoryAlt.mem @u0)) (HasType @x2 (PulseCore.MemoryAlt.mem @u0)))
     (HasType (PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.is_ghost_action))
  :named typing_PulseCore.MemoryAlt.is_ghost_action))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid typing_PulseCore.MemoryAlt.mem))
  :named typing_PulseCore.MemoryAlt.mem))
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
(declare-fun uu___47 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.is_ghost_action@tok @u0) @x1) @x2))
    :pattern ((PulseCore.BaseHeapSig.is_ghost_action @u0 @x1 @x2))
    :qid @kick_partial_app_51945d1960e6e9168c2e03f028950e9c))
  :named @kick_partial_app_51945d1960e6e9168c2e03f028950e9c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.MemoryAlt.is_ghost_action@tok @u0) @x1) @x2))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
    :qid @kick_partial_app_7537afe2aaa7abfc1f92d7caafd079a9))
  :named @kick_partial_app_7537afe2aaa7abfc1f92d7caafd079a9))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.MemoryAlt.is_ghost_action@tok @u0) @x1) @x2))
    :pattern ((PulseCore.MemoryAlt.is_ghost_action @u0 @x1 @x2))
    :qid @kick_partial_app_42b06f56af3f916a7ba59587b0e4dea9))
  :named @kick_partial_app_42b06f56af3f916a7ba59587b0e4dea9))
; Encoding query formula : forall (_: Prims.unit).
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Preorder.preorder_rel PulseCore.MemoryAlt.is_ghost_action ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Preorder.preorder_rel PulseCore.BaseHeapSig.is_ghost_action ==> p pure_result)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Preorder.preorder_rel PulseCore.MemoryAlt.is_ghost_action ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Preorder.preorder_rel PulseCore.MemoryAlt.is_ghost_action ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_action_preorder’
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
      (HasType @x0 Prims.unit)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(24,2-24,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 Prims.unit))
               ;; def=PulseCore.MemoryAlt.fst(23,8-23,53); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (or
                label_2
                ;; def=PulseCore.MemoryAlt.fst(23,8-23,53); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fst(23,8-23,53); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                 (FStar.Preorder.preorder_rel
                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                  (PulseCore.MemoryAlt.mem U_zero)
                  (PulseCore.MemoryAlt.is_ghost_action@tok U_zero)))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                (ApplyTT @x1 @x2)))
             :qid @query.2)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(24,2-24,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=PulseCore.BaseHeapSig.fsti(80,40-80,85); use=PulseCore.MemoryAlt.fst(24,4-24,28)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fsti(80,40-80,85); use=PulseCore.MemoryAlt.fst(24,4-24,28)
               (FStar.Preorder.preorder_rel
                (U_succ U_zero)
                (PulseCore.Heap2.heap U_zero)
                (PulseCore.BaseHeapSig.is_ghost_action@tok U_zero))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
              (ApplyTT @x1 @x2)))
            :qid @query.3)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(24,2-24,31)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_3 (HasType @x2 Prims.unit))
               ;; def=PulseCore.MemoryAlt.fsti(32,10-32,55); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (or
                label_4
                ;; def=PulseCore.MemoryAlt.fsti(32,10-32,55); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fsti(32,10-32,55); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                 (FStar.Preorder.preorder_rel
                  (U_succ (U_succ (U_succ (U_succ uu___47))))
                  (PulseCore.MemoryAlt.mem uu___47)
                  (PulseCore.MemoryAlt.is_ghost_action@tok uu___47)))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
                (ApplyTT @x1 @x2)))
             :qid @query.5)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(24,2-24,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=PulseCore.MemoryAlt.fst(23,8-23,53); use=PulseCore.MemoryAlt.fst(24,2-24,31)
              (Valid
               ;; def=PulseCore.MemoryAlt.fst(23,8-23,53); use=PulseCore.MemoryAlt.fst(24,2-24,31)
               (FStar.Preorder.preorder_rel
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (PulseCore.MemoryAlt.mem U_zero)
                (PulseCore.MemoryAlt.is_ghost_action@tok U_zero))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(24,2-24,31)
              (ApplyTT @x1 @x2)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.MemoryAlt.ghost_action_preorder, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun PulseCore.MemoryAlt.equiv (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.slprop (Universe) Term)
; Equation for PulseCore.BaseHeapSig.slprop
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.slprop @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid equation_PulseCore.BaseHeapSig.slprop))
  :named equation_PulseCore.BaseHeapSig.slprop))
; Equation for PulseCore.MemoryAlt.equiv
;;; Fact-ids: Name PulseCore.MemoryAlt.equiv; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(28,4-28,9); use=PulseCore.MemoryAlt.fst(28,4-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.equiv @u0 @x1 @x2)
     (Prims.eq2 (U_succ (U_succ (U_succ (U_succ @u0)))) (PulseCore.MemoryAlt.slprop @u0) @x1 @x2))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.equiv))
  :named equation_PulseCore.MemoryAlt.equiv))
; Equation for PulseCore.MemoryAlt.slprop
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.MemoryAlt.slprop @u0)
     (PulseCore.BaseHeapSig.slprop (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid equation_PulseCore.MemoryAlt.slprop))
  :named equation_PulseCore.MemoryAlt.slprop))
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
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid function_token_typing_PulseCore.Heap2.slprop))
  :named function_token_typing_PulseCore.Heap2.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.slprop @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.slprop))
  :named function_token_typing_PulseCore.MemoryAlt.slprop))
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
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.equiv; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(28,4-28,9); use=PulseCore.MemoryAlt.fst(28,4-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
      (HasType @x2 (PulseCore.MemoryAlt.slprop @u0)))
     (HasType (PulseCore.MemoryAlt.equiv @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.equiv))
  :named typing_PulseCore.MemoryAlt.equiv))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.slprop @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid typing_PulseCore.MemoryAlt.slprop))
  :named typing_PulseCore.MemoryAlt.slprop))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.MemoryAlt.equiv p q /\ (forall (pure_result: Prims.unit). p == q ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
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
      (and (HasType @x0 (PulseCore.MemoryAlt.slprop a)) (HasType @x1 (PulseCore.MemoryAlt.slprop a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.MemoryAlt.fst(36,14-36,25); use=PulseCore.MemoryAlt.fst(38,2-38,4)
          (Valid
           ;; def=PulseCore.MemoryAlt.fst(36,14-36,25); use=PulseCore.MemoryAlt.fst(38,2-38,4)
           (PulseCore.MemoryAlt.equiv a @x0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(38,2-38,4)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(37,13-37,19); use=PulseCore.MemoryAlt.fst(38,2-38,4)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(37,13-37,19); use=PulseCore.MemoryAlt.fst(38,2-38,4)
               (= @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(38,2-38,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(38,2-38,4)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(38,2-38,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(38,2-38,4)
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

; QUERY ID: (PulseCore.MemoryAlt.slprop_extensionality, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.MemoryAlt.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). PulseCore.MemoryAlt.equiv p p ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slprop_equiv_refl’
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
      (HasType @x0 (PulseCore.MemoryAlt.slprop uu___66))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(43,2-43,4)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(41,8-41,21); use=PulseCore.MemoryAlt.fst(43,2-43,4)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(41,8-41,21); use=PulseCore.MemoryAlt.fst(43,2-43,4)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(41,8-41,21); use=PulseCore.MemoryAlt.fst(43,2-43,4)
                (PulseCore.MemoryAlt.equiv uu___66 @x0 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(43,2-43,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(43,2-43,4)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(43,2-43,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(43,2-43,4)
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

; QUERY ID: (PulseCore.MemoryAlt.slprop_equiv_refl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun PulseCore.Heap2.core_ref () Term)
(declare-fun PulseCore.Heap2.core_ref_is_null (Term) Term)
(declare-fun PulseCore.Heap2.core_ref_null (Dummy_sort) Term)
(declare-fun PulseCore.MemoryAlt.core_ref () Term)
(declare-fun PulseCore.MemoryAlt.core_ref_null (Dummy_sort) Term)
(declare-fun Tm_refine_f7b8b240fbda6914e72e607a72a8723d (Term) Term)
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
; Equation for PulseCore.MemoryAlt.core_ref
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (= PulseCore.MemoryAlt.core_ref PulseCore.Heap2.core_ref)
  :named equation_PulseCore.MemoryAlt.core_ref))
; Equation for PulseCore.MemoryAlt.core_ref_null
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(50,4-50,17); use=PulseCore.MemoryAlt.fst(50,4-50,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.MemoryAlt.fst(50,4-50,17); use=PulseCore.MemoryAlt.fst(50,4-50,17)
     (PulseCore.MemoryAlt.core_ref_null @u0)
     (PulseCore.Heap2.core_ref_null Dummy_value))
    :pattern
     (;; def=PulseCore.MemoryAlt.fst(50,4-50,17); use=PulseCore.MemoryAlt.fst(50,4-50,17)
      (PulseCore.MemoryAlt.core_ref_null @u0))
    :qid equation_PulseCore.MemoryAlt.core_ref_null))
  :named equation_PulseCore.MemoryAlt.core_ref_null))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap2.core_ref))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (HasType PulseCore.MemoryAlt.core_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.MemoryAlt.core_ref))
; haseq for Tm_refine_f7b8b240fbda6914e72e607a72a8723d
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fsti(68,36-68,72)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0))))
    :qid haseqTm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named haseqTm_refine_f7b8b240fbda6914e72e607a72a8723d))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fsti(68,36-68,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.Heap2.fsti(68,45-68,70)
      (iff
       ;; def=PulseCore.Heap2.fsti(68,36-68,37); use=PulseCore.Heap2.fsti(68,45-68,46)
       (BoxBool_proj_0 @x1)
       ;; def=PulseCore.Heap2.fsti(68,52-68,70); use=PulseCore.Heap2.fsti(68,52-68,70)
       (= @x2 (PulseCore.Heap2.core_ref_null Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x2)))
    :qid refinement_interpretation_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named refinement_interpretation_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,36-68,72); use=PulseCore.Heap2.fsti(68,36-68,72)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f7b8b240fbda6914e72e607a72a8723d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
  :named refinement_kinding_Tm_refine_f7b8b240fbda6914e72e607a72a8723d))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ref (Tm_type U_zero)) :named typing_PulseCore.Heap2.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ref_is_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(68,4-68,20); use=PulseCore.Heap2.fsti(68,4-68,20)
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
;;; Fact-ids: Name PulseCore.Heap2.core_ref_null; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(60,4-60,17); use=PulseCore.Heap2.fsti(60,4-60,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Heap2.core_ref_null @u0) PulseCore.Heap2.core_ref)
    :pattern ((PulseCore.Heap2.core_ref_null @u0))
    :qid typing_PulseCore.Heap2.core_ref_null))
  :named typing_PulseCore.Heap2.core_ref_null))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (HasType PulseCore.MemoryAlt.core_ref (Tm_type U_zero))
  :named typing_PulseCore.MemoryAlt.core_ref))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(50,4-50,17); use=PulseCore.MemoryAlt.fst(50,4-50,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.MemoryAlt.core_ref_null @u0) PulseCore.MemoryAlt.core_ref)
    :pattern ((PulseCore.MemoryAlt.core_ref_null @u0))
    :qid typing_PulseCore.MemoryAlt.core_ref_null))
  :named typing_PulseCore.MemoryAlt.core_ref_null))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (r: PulseCore.MemoryAlt.core_ref).
;   (* - Could not prove post-condition *)
;   (PulseCore.Heap2.core_ref_is_null r <==> r == PulseCore.Heap2.core_ref_null) ==>
;   (PulseCore.Heap2.core_ref_is_null r <==> r == PulseCore.MemoryAlt.core_ref_null)
; Context: While encoding a query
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 PulseCore.MemoryAlt.core_ref)
       ;; def=PulseCore.Heap2.fsti(68,45-68,70); use=PulseCore.MemoryAlt.fst(54,2-54,36)
       (iff
        ;; def=PulseCore.Heap2.fsti(68,36-68,37); use=PulseCore.MemoryAlt.fst(54,2-54,36)
        (BoxBool_proj_0 (PulseCore.Heap2.core_ref_is_null @x0))
        ;; def=PulseCore.Heap2.fsti(68,52-68,70); use=PulseCore.MemoryAlt.fst(54,2-54,36)
        (= @x0 (PulseCore.Heap2.core_ref_null Dummy_value))))
      ;; def=PulseCore.MemoryAlt.fst(53,11-53,36); use=PulseCore.MemoryAlt.fst(54,2-54,36)
      (or
       label_1
       ;; def=PulseCore.MemoryAlt.fst(53,11-53,36); use=PulseCore.MemoryAlt.fst(54,2-54,36)
       (iff
        ;; def=PulseCore.MemoryAlt.fst(53,2-53,3); use=PulseCore.MemoryAlt.fst(54,2-54,36)
        (BoxBool_proj_0 (PulseCore.Heap2.core_ref_is_null @x0))
        ;; def=PulseCore.MemoryAlt.fst(53,18-53,36); use=PulseCore.MemoryAlt.fst(54,2-54,36)
        (= @x0 (PulseCore.MemoryAlt.core_ref_null Dummy_value)))))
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

; QUERY ID: (PulseCore.MemoryAlt.core_ref_is_null, 1)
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
(declare-fun PulseCore.MemoryAlt.core_ref_is_null (Term) Term)
(declare-fun PulseCore.MemoryAlt.null (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.ref (Universe Term Term) Term)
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
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_46a753478b2685d3670920d719dc5bc8 (Term) Term)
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
; Equation for PulseCore.MemoryAlt.core_ref_is_null
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_is_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(52,4-52,20); use=PulseCore.MemoryAlt.fst(52,4-52,20)
  (forall ((@x0 Term))
   (! (= (PulseCore.MemoryAlt.core_ref_is_null @x0) (PulseCore.Heap2.core_ref_is_null @x0))
    :pattern ((PulseCore.MemoryAlt.core_ref_is_null @x0))
    :qid equation_PulseCore.MemoryAlt.core_ref_is_null))
  :named equation_PulseCore.MemoryAlt.core_ref_is_null))
; Equation for PulseCore.MemoryAlt.null
;;; Fact-ids: Name PulseCore.MemoryAlt.null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(70,4-70,8); use=PulseCore.MemoryAlt.fsti(70,4-70,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.MemoryAlt.null @u0 @x1 @x2) (PulseCore.MemoryAlt.core_ref_null Dummy_value))
    :pattern ((PulseCore.MemoryAlt.null @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.null))
  :named equation_PulseCore.MemoryAlt.null))
; Equation for PulseCore.MemoryAlt.ref
;;; Fact-ids: Name PulseCore.MemoryAlt.ref; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(62,4-62,7); use=PulseCore.MemoryAlt.fsti(62,4-62,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.MemoryAlt.ref @u0 @x1 @x2) PulseCore.MemoryAlt.core_ref)
    :pattern ((PulseCore.MemoryAlt.ref @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.ref))
  :named equation_PulseCore.MemoryAlt.ref))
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
; haseq for Tm_refine_46a753478b2685d3670920d719dc5bc8
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_is_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(72,36-72,72); use=PulseCore.MemoryAlt.fst(52,4-52,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x0))))
    :qid haseqTm_refine_46a753478b2685d3670920d719dc5bc8))
  :named haseqTm_refine_46a753478b2685d3670920d719dc5bc8))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_is_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(72,36-72,72); use=PulseCore.MemoryAlt.fst(52,4-52,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.MemoryAlt.fsti(72,45-72,70); use=PulseCore.MemoryAlt.fst(52,4-52,20)
      (iff
       ;; def=PulseCore.MemoryAlt.fsti(72,36-72,37); use=PulseCore.MemoryAlt.fst(52,4-52,20)
       (BoxBool_proj_0 @x1)
       ;; def=PulseCore.MemoryAlt.fsti(72,52-72,70); use=PulseCore.MemoryAlt.fst(52,4-52,20)
       (= @x2 (PulseCore.MemoryAlt.core_ref_null Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x2)))
    :qid refinement_interpretation_Tm_refine_46a753478b2685d3670920d719dc5bc8))
  :named refinement_interpretation_Tm_refine_46a753478b2685d3670920d719dc5bc8))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_is_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(72,36-72,72); use=PulseCore.MemoryAlt.fst(52,4-52,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_46a753478b2685d3670920d719dc5bc8))
  :named refinement_kinding_Tm_refine_46a753478b2685d3670920d719dc5bc8))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ref_is_null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(52,4-52,20); use=PulseCore.MemoryAlt.fst(52,4-52,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.MemoryAlt.core_ref)
     (HasType
      (PulseCore.MemoryAlt.core_ref_is_null @x0)
      (Tm_refine_46a753478b2685d3670920d719dc5bc8 @x0)))
    :pattern ((PulseCore.MemoryAlt.core_ref_is_null @x0))
    :qid typing_PulseCore.MemoryAlt.core_ref_is_null))
  :named typing_PulseCore.MemoryAlt.core_ref_is_null))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.null; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(70,4-70,8); use=PulseCore.MemoryAlt.fsti(70,4-70,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ @u0)))))
      (HasType @x2 (FStar.PCM.pcm (U_succ (U_succ (U_succ @u0))) @x1)))
     (HasType (PulseCore.MemoryAlt.null @u0 @x1 @x2) (PulseCore.MemoryAlt.ref @u0 @x1 @x2)))
    :pattern ((PulseCore.MemoryAlt.null @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.null))
  :named typing_PulseCore.MemoryAlt.null))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.ref; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(62,4-62,7); use=PulseCore.MemoryAlt.fsti(62,4-62,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ @u0)))))
      (HasType @x2 (FStar.PCM.pcm (U_succ (U_succ (U_succ @u0))) @x1)))
     (HasType (PulseCore.MemoryAlt.ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((PulseCore.MemoryAlt.ref @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.ref))
  :named typing_PulseCore.MemoryAlt.ref))
(push) ;; push{1
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (r: PulseCore.MemoryAlt.ref a pcm).
;   (* - Could not prove post-condition *)
;   (PulseCore.MemoryAlt.core_ref_is_null r <==> r == PulseCore.MemoryAlt.core_ref_null) ==>
;   (PulseCore.MemoryAlt.core_ref_is_null r <==> r == PulseCore.MemoryAlt.null)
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___83)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___83))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ref uu___83 @x0 @x1))
       ;; def=PulseCore.MemoryAlt.fsti(72,45-72,70); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
       (iff
        ;; def=PulseCore.MemoryAlt.fsti(72,36-72,37); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
        (BoxBool_proj_0 (PulseCore.MemoryAlt.core_ref_is_null @x2))
        ;; def=PulseCore.MemoryAlt.fsti(72,52-72,70); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
        (= @x2 (PulseCore.MemoryAlt.core_ref_null Dummy_value))))
      ;; def=PulseCore.MemoryAlt.fsti(76,59-76,75); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
      (or
       label_1
       ;; def=PulseCore.MemoryAlt.fsti(76,59-76,75); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
       (iff
        ;; def=PulseCore.MemoryAlt.fsti(76,52-76,53); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
        (BoxBool_proj_0 (PulseCore.MemoryAlt.core_ref_is_null @x2))
        ;; def=PulseCore.MemoryAlt.fsti(76,66-76,75); use=PulseCore.MemoryAlt.fsti(76,80-76,98)
        (= @x2 (PulseCore.MemoryAlt.null uu___83 @x0 @x1)))))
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

; QUERY ID: (PulseCore.MemoryAlt.is_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.emp (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.star (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.emp (Universe) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.emp (Universe) Term)
(declare-fun PulseCore.MemoryAlt.star (Universe Term Term) Term)
; Equation for PulseCore.BaseHeapSig.emp
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.emp @u0) (PulseCore.Heap2.emp @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid equation_PulseCore.BaseHeapSig.emp))
  :named equation_PulseCore.BaseHeapSig.emp))
; Equation for PulseCore.BaseHeapSig.star
;;; Fact-ids: Name PulseCore.BaseHeapSig.star; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(50,4-50,8); use=PulseCore.BaseHeapSig.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.star @u0 @x1 @x2) (PulseCore.Heap2.star @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.star @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.star))
  :named equation_PulseCore.BaseHeapSig.star))
; Equation for PulseCore.MemoryAlt.emp
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.emp @u0) (PulseCore.BaseHeapSig.emp (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid equation_PulseCore.MemoryAlt.emp))
  :named equation_PulseCore.MemoryAlt.emp))
; Equation for PulseCore.MemoryAlt.star
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.star @u0 @x1 @x2)
     (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ @u0))) @x1 @x2))
    :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.star))
  :named equation_PulseCore.MemoryAlt.star))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.emp))
  :named function_token_typing_PulseCore.BaseHeapSig.emp))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(191,4-191,7); use=PulseCore.Heap2.fsti(191,4-191,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid function_token_typing_PulseCore.Heap2.emp))
  :named function_token_typing_PulseCore.Heap2.emp))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.emp @u0) (PulseCore.MemoryAlt.slprop @u0))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.emp))
  :named function_token_typing_PulseCore.MemoryAlt.emp))
; Lemma: PulseCore.MemoryAlt.slprop_equiv_refl
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop_equiv_refl; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
     ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fst(40,4-40,21)
     (Valid
      ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fst(40,4-40,21)
      (PulseCore.MemoryAlt.equiv @u0 @x1 @x1)))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x1))
    :qid lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
  :named lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid typing_PulseCore.BaseHeapSig.emp))
  :named typing_PulseCore.BaseHeapSig.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(191,4-191,7); use=PulseCore.Heap2.fsti(191,4-191,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid typing_PulseCore.Heap2.emp))
  :named typing_PulseCore.Heap2.emp))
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
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.emp @u0) (PulseCore.MemoryAlt.slprop @u0))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid typing_PulseCore.MemoryAlt.emp))
  :named typing_PulseCore.MemoryAlt.emp))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
      (HasType @x2 (PulseCore.MemoryAlt.slprop @u0)))
     (HasType (PulseCore.MemoryAlt.star @u0 @x1 @x2) (PulseCore.MemoryAlt.slprop @u0)))
    :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.star))
  :named typing_PulseCore.MemoryAlt.star))
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: PulseCore.MemoryAlt.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.MemoryAlt.equiv p (PulseCore.MemoryAlt.star p PulseCore.MemoryAlt.emp) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         p == PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp ==> p pure_result)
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
      (HasType @x0 (PulseCore.MemoryAlt.slprop uu___41))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(59,2-59,14)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(58,8-58,34); use=PulseCore.MemoryAlt.fst(59,2-59,14)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(58,8-58,34); use=PulseCore.MemoryAlt.fst(59,2-59,14)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(58,8-58,34); use=PulseCore.MemoryAlt.fst(59,2-59,14)
                (PulseCore.MemoryAlt.equiv
                 uu___41
                 @x0
                 (PulseCore.MemoryAlt.star uu___41 @x0 (PulseCore.MemoryAlt.emp uu___41))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(59,2-59,14)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=PulseCore.BaseHeapSig.fsti(71,32-71,53); use=PulseCore.MemoryAlt.fst(59,4-59,12)
             (=
              @x0
              (PulseCore.BaseHeapSig.star
               (U_succ (U_succ (U_succ uu___41)))
               @x0
               (PulseCore.BaseHeapSig.emp (U_succ (U_succ (U_succ uu___41)))))))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(59,2-59,14)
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

; QUERY ID: (PulseCore.MemoryAlt.emp_unit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.pure (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.pure (Universe Term) Term)
; Equation for PulseCore.MemoryAlt.pure
;;; Fact-ids: Name PulseCore.MemoryAlt.pure; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(80,4-80,8); use=PulseCore.MemoryAlt.fsti(80,4-80,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.MemoryAlt.pure @u0 @x1)
     (PulseCore.BaseHeapSig.pure (U_succ (U_succ (U_succ @u0))) @x1))
    :pattern ((PulseCore.MemoryAlt.pure @u0 @x1))
    :qid equation_PulseCore.MemoryAlt.pure))
  :named equation_PulseCore.MemoryAlt.pure))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(48,4-48,8); use=PulseCore.BaseHeapSig.fsti(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.BaseHeapSig.pure @u0 @x1) (PulseCore.BaseHeapSig.slprop @u0)))
    :pattern ((PulseCore.BaseHeapSig.pure @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.pure))
  :named typing_PulseCore.BaseHeapSig.pure))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.pure; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(80,4-80,8); use=PulseCore.MemoryAlt.fsti(80,4-80,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.MemoryAlt.pure @u0 @x1) (PulseCore.MemoryAlt.slprop @u0)))
    :pattern ((PulseCore.MemoryAlt.pure @u0 @x1))
    :qid typing_PulseCore.MemoryAlt.pure))
  :named typing_PulseCore.MemoryAlt.pure))
(push) ;; push{1
; universe local constant
(declare-fun uu___52 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop) (q: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post u#0 Prims.unit).
;     (forall (pure_result: Prims.unit).
;         ((p <==> q) ==>
;           PulseCore.MemoryAlt.equiv u#uu___52
;             (PulseCore.MemoryAlt.pure u#uu___52 p)
;             (PulseCore.MemoryAlt.pure u#uu___52 q)) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         ((p <==> q) <==> Prims.eq2 u#0 #Prims.prop p q) ==> p pure_result)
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
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(65,2-65,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (implies
               ;; def=PulseCore.MemoryAlt.fst(64,9-64,19); use=PulseCore.MemoryAlt.fst(65,2-65,45)
               (iff
                ;; def=PulseCore.MemoryAlt.fst(63,16-63,17); use=PulseCore.MemoryAlt.fst(64,10-64,11)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fst(63,16-63,17); use=PulseCore.MemoryAlt.fst(64,10-64,11)
                 @x0)
                ;; def=PulseCore.MemoryAlt.fst(63,18-63,19); use=PulseCore.MemoryAlt.fst(64,17-64,18)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fst(63,18-63,19); use=PulseCore.MemoryAlt.fst(64,17-64,18)
                 @x1))
               ;; def=PulseCore.MemoryAlt.fst(64,24-64,55); use=PulseCore.MemoryAlt.fst(65,2-65,45)
               (or
                label_2
                ;; def=PulseCore.MemoryAlt.fst(64,24-64,55); use=PulseCore.MemoryAlt.fst(65,2-65,45)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fst(64,24-64,55); use=PulseCore.MemoryAlt.fst(65,2-65,45)
                 (PulseCore.MemoryAlt.equiv
                  uu___52
                  (PulseCore.MemoryAlt.pure uu___52 @x0)
                  (PulseCore.MemoryAlt.pure uu___52 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(65,2-65,45)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=PulseCore.MemoryAlt.fst(65,36-65,41)
             (iff
              ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=PulseCore.MemoryAlt.fst(65,36-65,41)
              (iff
               ;; def=PulseCore.MemoryAlt.fst(63,16-63,17); use=PulseCore.MemoryAlt.fst(65,42-65,43)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(63,16-63,17); use=PulseCore.MemoryAlt.fst(65,42-65,43)
                @x0)
               ;; def=PulseCore.MemoryAlt.fst(63,18-63,19); use=PulseCore.MemoryAlt.fst(65,44-65,45)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(63,18-63,19); use=PulseCore.MemoryAlt.fst(65,44-65,45)
                @x1))
              ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=PulseCore.MemoryAlt.fst(65,36-65,41)
              (= @x0 @x1)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(65,2-65,45)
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

; QUERY ID: (PulseCore.MemoryAlt.pure_equiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post u#0 Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.MemoryAlt.equiv u#uu___41
;           (PulseCore.MemoryAlt.pure u#uu___41 Prims.l_True)
;           (PulseCore.MemoryAlt.emp u#uu___41) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.eq2 u#(4 + uu___41)
;           #(PulseCore.BaseHeapSig.slprop u#(3 + uu___41))
;           (PulseCore.BaseHeapSig.pure u#(3 + uu___41) Prims.l_True)
;           (PulseCore.BaseHeapSig.emp u#(3 + uu___41)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_true_emp’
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
      (HasType @x0 Prims.unit)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(69,2-69,28)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(68,8-68,35); use=PulseCore.MemoryAlt.fst(69,2-69,28)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(68,8-68,35); use=PulseCore.MemoryAlt.fst(69,2-69,28)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(68,8-68,35); use=PulseCore.MemoryAlt.fst(69,2-69,28)
                (PulseCore.MemoryAlt.equiv
                 uu___41
                 (PulseCore.MemoryAlt.pure uu___41 Prims.l_True)
                 (PulseCore.MemoryAlt.emp uu___41)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(69,2-69,28)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=PulseCore.BaseHeapSig.fsti(77,29-77,47); use=PulseCore.MemoryAlt.fst(69,4-69,17)
             (=
              (PulseCore.BaseHeapSig.pure (U_succ (U_succ (U_succ uu___41))) Prims.l_True)
              (PulseCore.BaseHeapSig.emp (U_succ (U_succ (U_succ uu___41))))))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(69,2-69,28)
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

; QUERY ID: (PulseCore.MemoryAlt.pure_true_emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.MemoryAlt.slprop u#uu___48) (p2: PulseCore.MemoryAlt.slprop u#uu___48).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post u#0 Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.MemoryAlt.equiv u#uu___48
;           (PulseCore.MemoryAlt.star u#uu___48 p1 p2)
;           (PulseCore.MemoryAlt.star u#uu___48 p2 p1) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.eq2 u#(4 + uu___48)
;           #(PulseCore.BaseHeapSig.slprop u#(3 + uu___48))
;           (PulseCore.BaseHeapSig.star u#(3 + uu___48) p1 p2)
;           (PulseCore.BaseHeapSig.star u#(3 + uu___48) p2 p1) ==>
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
       (HasType @x0 (PulseCore.MemoryAlt.slprop uu___48))
       (HasType @x1 (PulseCore.MemoryAlt.slprop uu___48)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(74,2-74,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(73,8-73,47); use=PulseCore.MemoryAlt.fst(74,2-74,26)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(73,8-73,47); use=PulseCore.MemoryAlt.fst(74,2-74,26)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(73,8-73,47); use=PulseCore.MemoryAlt.fst(74,2-74,26)
                (PulseCore.MemoryAlt.equiv
                 uu___48
                 (PulseCore.MemoryAlt.star uu___48 @x0 @x1)
                 (PulseCore.MemoryAlt.star uu___48 @x1 @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(74,2-74,26)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=PulseCore.BaseHeapSig.fsti(65,43-65,65); use=PulseCore.MemoryAlt.fst(74,4-74,20)
             (=
              (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ uu___48))) @x0 @x1)
              (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ uu___48))) @x1 @x0)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(74,2-74,26)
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

; QUERY ID: (PulseCore.MemoryAlt.star_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___59 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.MemoryAlt.slprop u#uu___59)
;   (p2: PulseCore.MemoryAlt.slprop u#uu___59)
;   (p3: PulseCore.MemoryAlt.slprop u#uu___59).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post u#0 Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.MemoryAlt.equiv u#uu___59
;           (PulseCore.MemoryAlt.star u#uu___59 p1 (PulseCore.MemoryAlt.star u#uu___59 p2 p3))
;           (PulseCore.MemoryAlt.star u#uu___59 (PulseCore.MemoryAlt.star u#uu___59 p1 p2) p3) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.eq2 u#(4 + uu___59)
;           #(PulseCore.BaseHeapSig.slprop u#(3 + uu___59))
;           (PulseCore.BaseHeapSig.star u#(3 + uu___59)
;               (PulseCore.BaseHeapSig.star u#(3 + uu___59) p1 p2)
;               p3)
;           (PulseCore.BaseHeapSig.star u#(3 + uu___59)
;               p1
;               (PulseCore.BaseHeapSig.star u#(3 + uu___59) p2 p3)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_associative’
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
       (HasType @x0 (PulseCore.MemoryAlt.slprop uu___59))
       (HasType @x1 (PulseCore.MemoryAlt.slprop uu___59))
       (HasType @x2 (PulseCore.MemoryAlt.slprop uu___59)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(80,2-80,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(77,8-79,37); use=PulseCore.MemoryAlt.fst(80,2-80,29)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(77,8-79,37); use=PulseCore.MemoryAlt.fst(80,2-80,29)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(77,8-79,37); use=PulseCore.MemoryAlt.fst(80,2-80,29)
                (PulseCore.MemoryAlt.equiv
                 uu___59
                 (PulseCore.MemoryAlt.star uu___59 @x0 (PulseCore.MemoryAlt.star uu___59 @x1 @x2))
                 (PulseCore.MemoryAlt.star uu___59 (PulseCore.MemoryAlt.star uu___59 @x0 @x1) @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(80,2-80,29)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=PulseCore.BaseHeapSig.fsti(66,35-66,75); use=PulseCore.MemoryAlt.fst(80,4-80,20)
             (=
              (PulseCore.BaseHeapSig.star
               (U_succ (U_succ (U_succ uu___59)))
               (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ uu___59))) @x0 @x1)
               @x2)
              (PulseCore.BaseHeapSig.star
               (U_succ (U_succ (U_succ uu___59)))
               @x0
               (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ uu___59))) @x1 @x2))))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(80,2-80,29)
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

; QUERY ID: (PulseCore.MemoryAlt.star_associative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p1: PulseCore.MemoryAlt.slprop u#uu___66)
;   (p2: PulseCore.MemoryAlt.slprop u#uu___66)
;   (p3: PulseCore.MemoryAlt.slprop u#uu___66)
;   (p4: PulseCore.MemoryAlt.slprop u#uu___66).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post u#0 Prims.unit).
;     PulseCore.MemoryAlt.equiv u#uu___66 p1 p3 /\ PulseCore.MemoryAlt.equiv u#uu___66 p2 p4 /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.MemoryAlt.equiv u#uu___66
;           (PulseCore.MemoryAlt.star u#uu___66 p1 p2)
;           (PulseCore.MemoryAlt.star u#uu___66 p3 p4) ==>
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
       (HasType @x0 (PulseCore.MemoryAlt.slprop uu___66))
       (HasType @x1 (PulseCore.MemoryAlt.slprop uu___66))
       (HasType @x2 (PulseCore.MemoryAlt.slprop uu___66))
       (HasType @x3 (PulseCore.MemoryAlt.slprop uu___66)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.MemoryAlt.fst(83,20-83,33); use=PulseCore.MemoryAlt.fst(85,2-85,4)
          (Valid
           ;; def=PulseCore.MemoryAlt.fst(83,20-83,33); use=PulseCore.MemoryAlt.fst(85,2-85,4)
           (PulseCore.MemoryAlt.equiv uu___66 @x0 @x2))
          ;; def=PulseCore.MemoryAlt.fst(83,37-83,50); use=PulseCore.MemoryAlt.fst(85,2-85,4)
          (Valid
           ;; def=PulseCore.MemoryAlt.fst(83,37-83,50); use=PulseCore.MemoryAlt.fst(85,2-85,4)
           (PulseCore.MemoryAlt.equiv uu___66 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.MemoryAlt.fst(85,2-85,4)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=PulseCore.MemoryAlt.fst(84,19-84,56); use=PulseCore.MemoryAlt.fst(85,2-85,4)
              (or
               label_2
               ;; def=PulseCore.MemoryAlt.fst(84,19-84,56); use=PulseCore.MemoryAlt.fst(85,2-85,4)
               (Valid
                ;; def=PulseCore.MemoryAlt.fst(84,19-84,56); use=PulseCore.MemoryAlt.fst(85,2-85,4)
                (PulseCore.MemoryAlt.equiv
                 uu___66
                 (PulseCore.MemoryAlt.star uu___66 @x0 @x1)
                 (PulseCore.MemoryAlt.star uu___66 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(85,2-85,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(85,2-85,4)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(85,2-85,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.MemoryAlt.fst(85,2-85,4)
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

; QUERY ID: (PulseCore.MemoryAlt.star_congruence, 1)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun PulseCore.BaseHeapSig.affine_mem_prop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.full_mem (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.full_mem_pred (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.full_mem_pred@tok (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.interp (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.interp@tok (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.is_affine_mem_prop (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.maybe_ghost_action (Universe Term Term Term) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.full_heap_pred (Universe Term) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.ens_t (Universe Universe Term Term) Term)
(declare-fun PulseCore.HoareStateMonad.req_t (Universe Term) Term)
(declare-fun PulseCore.HoareStateMonad.st (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.MemoryAlt._PST (Universe Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.MemoryAlt._pst_action_except (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.MemoryAlt.full_mem (Universe) Term)
(declare-fun PulseCore.MemoryAlt.full_mem_pred (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.interp (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.maybe_ghost_action (Universe Term Term Term) Term)
(declare-fun Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 (Universe Term Term) Term)
(declare-fun Tm_abs_424a81319c7add5a56d8108662cd6db7 (Universe Term Term) Term)
(declare-fun
 Tm_abs_54fcad44f09f4f92696378cfa45ec38e
 (Universe Term Universe Term Term Term Term)
 Term)
(declare-fun Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 (Universe Term) Term)
; frame: slprop u#uu___130   -> Prims.Tot (_PST u#uu___131 u#uu___130 a maybe_ghost expects provides frame)
(declare-fun Tm_arrow_302c53b439f0f478e810e4820da07a69 (Universe Universe Term Term Term Term) Term)
; _: a -> Prims.Tot (slprop u#uu___292)
(declare-fun Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 (Term Universe Universe) Term)
; m0: full_mem u#uu___292 -> Prims.Tot prop
(declare-fun Tm_arrow_698f05fa2c9b5871a34421832653b1ee (Universe) Term)
; p: slprop -> affine_mem_prop
(declare-fun Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de (Universe) Term)
; _: heap -> Prims.prop
(declare-fun Tm_arrow_d226326c1fdfbeb041375effaed2be94 (Universe) Term)
; _: mem -> Prims.prop
(declare-fun Tm_arrow_d7596da2852b346f595f5c8f942306cb (Universe) Term)
; _: s -> _: a -> _: s -> Prims.prop
(declare-fun Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d (Term Term Universe Universe) Term)
; s0: s{pre s0} -> res: (a & s){post s0 res._1 res._2}
(declare-fun Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 (Universe Term Term Universe Term Term) Term)
; m0: full_mem u#uu___292 -> x: a -> m1: full_mem u#uu___292 -> Prims.Tot prop
(declare-fun Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 (Universe Term Universe) Term)
(declare-fun Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 (Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_2da9f3b347459b65d2b2b88958ad0770 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_8e626e3e76a54deef61898713c443ceb (Universe) Term)
(declare-fun Tm_refine_dc9d0f5ab273de75f750047177fafc35 (Universe) Term)
(declare-fun Tm_refine_f75e9821ae38e795e83d7c021c9ff31c (Universe Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple2
    (FStar.Pervasives.Native.Mktuple2_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_2 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem_pred; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.BaseHeapSig.full_mem_pred @u0 @x1)
     (ApplyTT (PulseCore.BaseHeapSig.full_mem_pred@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.full_mem_pred @u0 @x1))
    :qid @kick_partial_app_206b7b5b58a0c4b0716ed8e7008be789))
  :named @kick_partial_app_206b7b5b58a0c4b0716ed8e7008be789))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.step_t; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_657e8844089d78c784cfce318ac1056d))
  :named @kick_partial_app_657e8844089d78c784cfce318ac1056d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.interp; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_b584343d7f22af2d0c10e28f657320f4))
  :named @kick_partial_app_b584343d7f22af2d0c10e28f657320f4))
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_d3ae76ff1ce8854abcef36065180145c))
  :named @kick_partial_app_d3ae76ff1ce8854abcef36065180145c))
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
; interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2) (HasType @x7 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.2))
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u4 @u1 @x5 @x7 @x6 @x3)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u1 @x2 @x3 @u4 @x5 @x6)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
; interpretation_Tm_arrow_302c53b439f0f478e810e4820da07a69
;;; Fact-ids: Name PulseCore.MemoryAlt._pst_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(137,9-137,60); use=PulseCore.MemoryAlt.fsti(137,9-137,60)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_302c53b439f0f478e810e4820da07a69 @u1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(137,9-137,60); use=PulseCore.MemoryAlt.fsti(137,9-137,60)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (PulseCore.MemoryAlt.slprop @u1))
         (HasType (ApplyTT @x0 @x7) (PulseCore.MemoryAlt._PST @u2 @u1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_302c53b439f0f478e810e4820da07a69.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_302c53b439f0f478e810e4820da07a69 @u1 @u2 @x3 @x4 @x5 @x6)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_302c53b439f0f478e810e4820da07a69))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_302c53b439f0f478e810e4820da07a69))
; interpretation_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(117,3-120,28); use=PulseCore.MemoryAlt.fsti(120,13-120,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(117,3-120,28); use=PulseCore.MemoryAlt.fsti(120,13-120,28)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (PulseCore.MemoryAlt.slprop @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x1 @u2 @u3)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59))
; interpretation_Tm_arrow_698f05fa2c9b5871a34421832653b1ee
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(122,10-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_698f05fa2c9b5871a34421832653b1ee @u1))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(122,10-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,24)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.MemoryAlt.full_mem @u1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_698f05fa2c9b5871a34421832653b1ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_698f05fa2c9b5871a34421832653b1ee @u1)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_698f05fa2c9b5871a34421832653b1ee))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_698f05fa2c9b5871a34421832653b1ee))
; interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(117,3-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 @u1 @x2 @u3))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(117,3-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,26)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.MemoryAlt.full_mem @u1))
          (HasType @x5 @x2)
          (HasType @x6 (PulseCore.MemoryAlt.full_mem @u1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2.1))
      (IsTotFun @x0)
      ;; def=PulseCore.MemoryAlt.fsti(117,3-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,26)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (PulseCore.MemoryAlt.full_mem @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2.2))
      ;; def=PulseCore.MemoryAlt.fsti(117,3-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,26)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (PulseCore.MemoryAlt.full_mem @u1)) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 @u1 @x2 @u3)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2))
; Assumption: FStar.Pervasives.Native.tuple2__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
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
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple2))
  :named data_elim_FStar.Pervasives.Native.Mktuple2))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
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
; Equation for PulseCore.BaseHeapSig.maybe_ghost_action
;;; Fact-ids: Name PulseCore.BaseHeapSig.maybe_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(83,4-83,22); use=PulseCore.BaseHeapSig.fsti(83,4-83,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3)
     (Prims.l_imp (Prims.b2t @x1) (PulseCore.BaseHeapSig.is_ghost_action @u0 @x2 @x3)))
    :pattern ((PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.BaseHeapSig.maybe_ghost_action))
  :named defn_equation_PulseCore.BaseHeapSig.maybe_ghost_action))
; Equation for PulseCore.MemoryAlt.maybe_ghost_action
;;; Fact-ids: Name PulseCore.MemoryAlt.maybe_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(29,4-29,22); use=PulseCore.MemoryAlt.fsti(29,4-29,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3)
     (Prims.l_imp (Prims.b2t @x1) (PulseCore.MemoryAlt.is_ghost_action @u0 @x2 @x3)))
    :pattern ((PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.MemoryAlt.maybe_ghost_action))
  :named defn_equation_PulseCore.MemoryAlt.maybe_ghost_action))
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
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.full_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,4-82,12); use=PulseCore.BaseHeapSig.fsti(82,4-82,12)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.full_mem @u0) (Tm_refine_8e626e3e76a54deef61898713c443ceb @u0))
    :pattern ((PulseCore.BaseHeapSig.full_mem @u0))
    :qid equation_PulseCore.BaseHeapSig.full_mem))
  :named equation_PulseCore.BaseHeapSig.full_mem))
; Equation for PulseCore.BaseHeapSig.full_mem_pred
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem_pred; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(29,4-29,17); use=PulseCore.BaseHeapSig.fsti(29,4-29,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.full_mem_pred @u0 @x1) (PulseCore.Heap2.full_heap_pred @u0 @x1))
    :pattern ((PulseCore.BaseHeapSig.full_mem_pred @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.full_mem_pred))
  :named equation_PulseCore.BaseHeapSig.full_mem_pred))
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
; Equation for PulseCore.BaseHeapSig.maybe_ghost_action
;;; Fact-ids: Name PulseCore.BaseHeapSig.maybe_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(83,4-83,22); use=PulseCore.BaseHeapSig.fsti(83,4-83,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3))
     ;; def=PulseCore.BaseHeapSig.fsti(84,6-84,43); use=PulseCore.BaseHeapSig.fsti(84,6-84,43)
     (implies
      ;; def=PulseCore.BaseHeapSig.fsti(83,24-83,35); use=PulseCore.BaseHeapSig.fsti(84,6-84,17)
      (BoxBool_proj_0 @x1)
      ;; def=PulseCore.BaseHeapSig.fsti(84,22-84,43); use=PulseCore.BaseHeapSig.fsti(84,22-84,43)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(84,22-84,43); use=PulseCore.BaseHeapSig.fsti(84,22-84,43)
       (PulseCore.BaseHeapSig.is_ghost_action @u0 @x2 @x3))))
    :pattern ((PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.BaseHeapSig.maybe_ghost_action))
  :named equation_PulseCore.BaseHeapSig.maybe_ghost_action))
; Equation for PulseCore.HoareStateMonad.ens_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x2 @x3 @u0 @u1))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.HoareStateMonad.ens_t))
  :named equation_PulseCore.HoareStateMonad.ens_t))
; Equation for PulseCore.HoareStateMonad.req_t
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.HoareStateMonad.req_t @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid equation_PulseCore.HoareStateMonad.req_t))
  :named equation_PulseCore.HoareStateMonad.req_t))
; Equation for PulseCore.HoareStateMonad.st
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x4 @x2 @u1 @x5 @x3))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.HoareStateMonad.st))
  :named equation_PulseCore.HoareStateMonad.st))
; Equation for PulseCore.MemoryAlt._PST
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(116,4-116,8); use=PulseCore.MemoryAlt.fsti(116,4-116,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.MemoryAlt._PST @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (PulseCore.HoareStateMonad.st
      (U_succ (U_succ (U_succ (U_succ @u1))))
      @u0
      (PulseCore.MemoryAlt.full_mem @u1)
      @x2
      (Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 @u1 @x4 @x6)
      (Tm_abs_54fcad44f09f4f92696378cfa45ec38e @u1 @x2 @u0 @x3 @x4 @x6 @x5)))
    :pattern ((PulseCore.MemoryAlt._PST @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.MemoryAlt._PST))
  :named equation_PulseCore.MemoryAlt._PST))
; Equation for PulseCore.MemoryAlt._pst_action_except
;;; Fact-ids: Name PulseCore.MemoryAlt._pst_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(131,4-131,22); use=PulseCore.MemoryAlt.fsti(131,4-131,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.MemoryAlt._pst_action_except @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_302c53b439f0f478e810e4820da07a69 @u1 @u0 @x2 @x3 @x4 @x5))
    :pattern ((PulseCore.MemoryAlt._pst_action_except @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.MemoryAlt._pst_action_except))
  :named equation_PulseCore.MemoryAlt._pst_action_except))
; Equation for PulseCore.MemoryAlt.full_mem
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,4-112,12); use=PulseCore.MemoryAlt.fsti(112,4-112,12)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.full_mem @u0) (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u0))
    :pattern ((PulseCore.MemoryAlt.full_mem @u0))
    :qid equation_PulseCore.MemoryAlt.full_mem))
  :named equation_PulseCore.MemoryAlt.full_mem))
; Equation for PulseCore.MemoryAlt.full_mem_pred
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem_pred; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(87,4-87,17); use=PulseCore.MemoryAlt.fst(87,4-87,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.MemoryAlt.full_mem_pred @u0 @x1)
     (ApplyTT (PulseCore.BaseHeapSig.full_mem_pred@tok (U_succ (U_succ (U_succ @u0)))) @x1))
    :pattern ((PulseCore.MemoryAlt.full_mem_pred @u0 @x1))
    :qid equation_PulseCore.MemoryAlt.full_mem_pred))
  :named equation_PulseCore.MemoryAlt.full_mem_pred))
; Equation for PulseCore.MemoryAlt.interp
;;; Fact-ids: Name PulseCore.MemoryAlt.interp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(41,4-41,10); use=PulseCore.MemoryAlt.fsti(41,4-41,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.interp @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok (U_succ (U_succ (U_succ @u0)))) @x1) @x2))
    :pattern ((PulseCore.MemoryAlt.interp @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.interp))
  :named equation_PulseCore.MemoryAlt.interp))
; Equation for PulseCore.MemoryAlt.maybe_ghost_action
;;; Fact-ids: Name PulseCore.MemoryAlt.maybe_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(29,4-29,22); use=PulseCore.MemoryAlt.fsti(29,4-29,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3))
     ;; def=PulseCore.MemoryAlt.fsti(29,50-29,77); use=PulseCore.MemoryAlt.fsti(29,50-29,77)
     (implies
      ;; def=PulseCore.MemoryAlt.fsti(29,24-29,25); use=PulseCore.MemoryAlt.fsti(29,50-29,51)
      (BoxBool_proj_0 @x1)
      ;; def=PulseCore.MemoryAlt.fsti(29,56-29,77); use=PulseCore.MemoryAlt.fsti(29,56-29,77)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(29,56-29,77); use=PulseCore.MemoryAlt.fsti(29,56-29,77)
       (PulseCore.MemoryAlt.is_ghost_action @u0 @x2 @x3))))
    :pattern ((PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.MemoryAlt.maybe_ghost_action))
  :named equation_PulseCore.MemoryAlt.maybe_ghost_action))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Pervasives.Native.Mktuple2 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple2_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple2_@1 @x1))
      (= @x4 (FStar.Pervasives.Native.Mktuple2_@_a @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple2_@_b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,4-82,12); use=PulseCore.BaseHeapSig.fsti(82,4-82,12)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.full_mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.full_mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.full_mem))
  :named function_token_typing_PulseCore.BaseHeapSig.full_mem))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem_pred; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(29,4-29,17); use=PulseCore.BaseHeapSig.fsti(29,4-29,17)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.BaseHeapSig.full_mem_pred@tok @u0)
     (Tm_arrow_d226326c1fdfbeb041375effaed2be94 @u0))
    :pattern ((PulseCore.BaseHeapSig.full_mem_pred@tok @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.full_mem_pred))
  :named function_token_typing_PulseCore.BaseHeapSig.full_mem_pred))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,4-43,10); use=PulseCore.BaseHeapSig.fsti(43,4-43,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.BaseHeapSig.interp@tok @u0)
     (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0))
    :pattern ((PulseCore.BaseHeapSig.interp@tok @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.interp))
  :named function_token_typing_PulseCore.BaseHeapSig.interp))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,4-112,12); use=PulseCore.MemoryAlt.fsti(112,4-112,12)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.full_mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.full_mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.full_mem))
  :named function_token_typing_PulseCore.MemoryAlt.full_mem))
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
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; haseq for Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 29)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 29)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 29)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1))))
    :qid haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; haseq for Tm_refine_2da9f3b347459b65d2b2b88958ad0770
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x4 @x5))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named haseqTm_refine_2da9f3b347459b65d2b2b88958ad0770))
; haseq for Tm_refine_8e626e3e76a54deef61898713c443ceb
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,16-82,40); use=PulseCore.BaseHeapSig.fsti(82,16-82,40)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 138)) (Tm_refine_8e626e3e76a54deef61898713c443ceb @u0)))
     (Valid (Prims.hasEq (U_succ (U_unif 138)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 138)) (Tm_refine_8e626e3e76a54deef61898713c443ceb @u0))))
    :qid haseqTm_refine_8e626e3e76a54deef61898713c443ceb))
  :named haseqTm_refine_8e626e3e76a54deef61898713c443ceb))
; haseq for Tm_refine_dc9d0f5ab273de75f750047177fafc35
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,15-112,37); use=PulseCore.MemoryAlt.fsti(112,15-112,37)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ (U_unif 0)))))
       (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ (U_unif 0))))) (PulseCore.MemoryAlt.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ (U_unif 0)))))
        (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u0))))
    :qid haseqTm_refine_dc9d0f5ab273de75f750047177fafc35))
  :named haseqTm_refine_dc9d0f5ab273de75f750047177fafc35))
; haseq for Tm_refine_f75e9821ae38e795e83d7c021c9ff31c
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fsti(83,23-83,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 87)) (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 87)) (PulseCore.Heap2.heap @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 87)) (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1))))
    :qid haseqTm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named haseqTm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; interpretation_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(124,8-124,40); use=PulseCore.MemoryAlt.fsti(124,8-124,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 @u1 @x2 @x3) @x0)
     (PulseCore.MemoryAlt.interp @u1 (PulseCore.MemoryAlt.star @u1 @x2 @x3) @x0))
    :pattern ((ApplyTT (Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553))
  :named interpretation_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553))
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
; interpretation_Tm_abs_54fcad44f09f4f92696378cfa45ec38e
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(126,8-128,43); use=PulseCore.MemoryAlt.fsti(126,8-128,43)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (Tm_abs_54fcad44f09f4f92696378cfa45ec38e @u3 @x4 @u5 @x6 @x7 @x8 @x9) @x0)
       @x1)
      @x2)
     (Prims.l_and
      (Prims.l_and
       (PulseCore.MemoryAlt.maybe_ghost_action @u3 @x6 @x0 @x2)
       (PulseCore.MemoryAlt.interp @u3 (PulseCore.MemoryAlt.star @u3 @x7 @x8) @x0))
      (PulseCore.MemoryAlt.interp @u3 (PulseCore.MemoryAlt.star @u3 (ApplyTT @x9 @x1) @x8) @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (Tm_abs_54fcad44f09f4f92696378cfa45ec38e @u3 @x4 @u5 @x6 @x7 @x8 @x9) @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_54fcad44f09f4f92696378cfa45ec38e))
  :named interpretation_Tm_abs_54fcad44f09f4f92696378cfa45ec38e))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.1))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.2)))
  :named kinding_FStar.Pervasives.Native.tuple2@tok))
; kinding_Tm_arrow_302c53b439f0f478e810e4820da07a69
;;; Fact-ids: Name PulseCore.MemoryAlt._pst_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(137,9-137,60); use=PulseCore.MemoryAlt.fsti(137,9-137,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_302c53b439f0f478e810e4820da07a69 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u0)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_302c53b439f0f478e810e4820da07a69 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u0)))) @u1))))
    :qid kinding_Tm_arrow_302c53b439f0f478e810e4820da07a69))
  :named kinding_Tm_arrow_302c53b439f0f478e810e4820da07a69))
; kinding_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(117,3-120,28); use=PulseCore.MemoryAlt.fsti(120,13-120,28)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x0 @u1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x0 @u1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u2))))
    :qid kinding_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59))
  :named kinding_Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59))
; kinding_Tm_arrow_698f05fa2c9b5871a34421832653b1ee
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(122,10-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,24)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_698f05fa2c9b5871a34421832653b1ee @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern
     ((HasType
       (Tm_arrow_698f05fa2c9b5871a34421832653b1ee @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ @u0)))))))
    :qid kinding_Tm_arrow_698f05fa2c9b5871a34421832653b1ee))
  :named kinding_Tm_arrow_698f05fa2c9b5871a34421832653b1ee))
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
; kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb
;;; Fact-ids: Name PulseCore.BaseHeapSig.is_affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(36,26-36,37); use=PulseCore.BaseHeapSig.fsti(36,26-36,37)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
  :named kinding_Tm_arrow_d7596da2852b346f595f5c8f942306cb))
; kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-33,5); use=PulseCore.HoareStateMonad.fsti(28,2-33,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
     (Tm_type (U_max @u3 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_eaf4725ee2874e82ec2b0bece7285606 @u0 @x1 @x2 @u3 @x4 @x5)
       (Tm_type (U_max @u3 @u0))))
    :qid kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
  :named kinding_Tm_arrow_eaf4725ee2874e82ec2b0bece7285606))
; kinding_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(117,3-122,24); use=PulseCore.MemoryAlt.fsti(122,10-122,26)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 @u0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u0)))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 @u0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u0)))) @u2))))
    :qid kinding_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2))
  :named kinding_Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2))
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
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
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
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x6 @x7))
      ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
      (Valid
       ;; def=PulseCore.HoareStateMonad.fsti(31,12-31,33); use=PulseCore.HoareStateMonad.fsti(31,12-31,33)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u2 @u3 @x6 @x7 @x1))
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u2 @u3 @x6 @x7 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_interpretation_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,16-82,40); use=PulseCore.BaseHeapSig.fsti(82,16-82,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8e626e3e76a54deef61898713c443ceb @u2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(82,23-82,38); use=PulseCore.BaseHeapSig.fsti(82,23-82,38)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(82,23-82,38); use=PulseCore.BaseHeapSig.fsti(82,23-82,38)
       (PulseCore.BaseHeapSig.full_mem_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8e626e3e76a54deef61898713c443ceb @u2)))
    :qid refinement_interpretation_Tm_refine_8e626e3e76a54deef61898713c443ceb))
  :named refinement_interpretation_Tm_refine_8e626e3e76a54deef61898713c443ceb))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,15-112,37); use=PulseCore.MemoryAlt.fsti(112,15-112,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.MemoryAlt.mem @u2))
      ;; def=PulseCore.MemoryAlt.fsti(112,21-112,36); use=PulseCore.MemoryAlt.fsti(112,21-112,36)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(112,21-112,36); use=PulseCore.MemoryAlt.fsti(112,21-112,36)
       (PulseCore.MemoryAlt.full_mem_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u2)))
    :qid refinement_interpretation_Tm_refine_dc9d0f5ab273de75f750047177fafc35))
  :named refinement_interpretation_Tm_refine_dc9d0f5ab273de75f750047177fafc35))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.affine_mem_prop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,2-41,45); use=PulseCore.BaseHeapSig.fsti(41,2-41,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
  :named refinement_kinding_Tm_refine_08e393b54235e81c11e2c51ca6ea3f12))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,22-15,53); use=PulseCore.BaseHeapSig.fsti(15,22-15,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 29))))
    :pattern
     ((HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 29)))))
    :qid refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; refinement kinding
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.HoareStateMonad.fsti(29,7-33,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_2da9f3b347459b65d2b2b88958ad0770 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
  :named refinement_kinding_Tm_refine_2da9f3b347459b65d2b2b88958ad0770))
; refinement kinding
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,16-82,40); use=PulseCore.BaseHeapSig.fsti(82,16-82,40)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_8e626e3e76a54deef61898713c443ceb @u0) (Tm_type (U_succ (U_unif 138))))
    :pattern
     ((HasType (Tm_refine_8e626e3e76a54deef61898713c443ceb @u0) (Tm_type (U_succ (U_unif 138)))))
    :qid refinement_kinding_Tm_refine_8e626e3e76a54deef61898713c443ceb))
  :named refinement_kinding_Tm_refine_8e626e3e76a54deef61898713c443ceb))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,15-112,37); use=PulseCore.MemoryAlt.fsti(112,15-112,37)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_unif 0)))))))
    :pattern
     ((HasType
       (Tm_refine_dc9d0f5ab273de75f750047177fafc35 @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_unif 0))))))))
    :qid refinement_kinding_Tm_refine_dc9d0f5ab273de75f750047177fafc35))
  :named refinement_kinding_Tm_refine_dc9d0f5ab273de75f750047177fafc35))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.join; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(83,23-83,52); use=PulseCore.Heap2.fsti(83,23-83,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1) (Tm_type (U_succ (U_unif 87))))
    :pattern
     ((HasType (Tm_refine_f75e9821ae38e795e83d7c021c9ff31c @u0 @x1) (Tm_type (U_succ (U_unif 87)))))
    :qid refinement_kinding_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
  :named refinement_kinding_Tm_refine_f75e9821ae38e795e83d7c021c9ff31c))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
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
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple2))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple2))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.Native.tuple2@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple2@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem_pred; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(29,4-29,17); use=PulseCore.BaseHeapSig.fsti(29,4-29,17)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.BaseHeapSig.fsti(29,4-29,17); use=PulseCore.BaseHeapSig.fsti(29,4-29,17)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.BaseHeapSig.full_mem_pred@tok @u0) @x1)
       (PulseCore.BaseHeapSig.full_mem_pred @u0 @x1))
      :pattern ((ApplyTT (PulseCore.BaseHeapSig.full_mem_pred@tok @u0) @x1))
      :pattern ((PulseCore.BaseHeapSig.full_mem_pred @u0 @x1))
      :qid token_correspondence_PulseCore.BaseHeapSig.full_mem_pred.1))
    :pattern ((PulseCore.BaseHeapSig.full_mem_pred@tok @u0))
    :qid token_correspondence_PulseCore.BaseHeapSig.full_mem_pred))
  :named token_correspondence_PulseCore.BaseHeapSig.full_mem_pred))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,4-43,10); use=PulseCore.BaseHeapSig.fsti(43,4-43,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.BaseHeapSig.fsti(43,4-43,10); use=PulseCore.BaseHeapSig.fsti(43,4-43,10)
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(82,4-82,12); use=PulseCore.BaseHeapSig.fsti(82,4-82,12)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.full_mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.full_mem @u0))
    :qid typing_PulseCore.BaseHeapSig.full_mem))
  :named typing_PulseCore.BaseHeapSig.full_mem))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.full_mem_pred; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(29,4-29,17); use=PulseCore.BaseHeapSig.fsti(29,4-29,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.BaseHeapSig.full_mem_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.full_mem_pred @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.full_mem_pred))
  :named typing_PulseCore.BaseHeapSig.full_mem_pred))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,4-43,10); use=PulseCore.BaseHeapSig.fsti(43,4-43,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.BaseHeapSig.slprop @u0))
     (HasType (PulseCore.BaseHeapSig.interp @u0 @x1) (PulseCore.BaseHeapSig.affine_mem_prop @u0)))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.interp))
  :named typing_PulseCore.BaseHeapSig.interp))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.maybe_ghost_action; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(83,4-83,22); use=PulseCore.BaseHeapSig.fsti(83,4-83,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.bool)
      (HasType @x2 (PulseCore.BaseHeapSig.mem @u0))
      (HasType @x3 (PulseCore.BaseHeapSig.mem @u0)))
     (HasType (PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.BaseHeapSig.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.BaseHeapSig.maybe_ghost_action))
  :named typing_PulseCore.BaseHeapSig.maybe_ghost_action))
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
;;; Fact-ids: Name PulseCore.Heap2.full_heap_pred; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(346,4-346,18); use=PulseCore.Heap2.fsti(346,4-346,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap2.heap @u0))
     (HasType (PulseCore.Heap2.full_heap_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap2.full_heap_pred @u0 @x1))
    :qid typing_PulseCore.Heap2.full_heap_pred))
  :named typing_PulseCore.Heap2.full_heap_pred))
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
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,4-20,9); use=PulseCore.HoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.HoareStateMonad.ens_t))
  :named typing_PulseCore.HoareStateMonad.ens_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.req_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(19,4-19,9); use=PulseCore.HoareStateMonad.fsti(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.HoareStateMonad.req_t @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.HoareStateMonad.req_t @u0 @x1))
    :qid typing_PulseCore.HoareStateMonad.req_t))
  :named typing_PulseCore.HoareStateMonad.req_t))
; free var typing
;;; Fact-ids: Name PulseCore.HoareStateMonad.st; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(22,4-22,6); use=PulseCore.HoareStateMonad.fsti(22,4-22,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.HoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.HoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType (PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.HoareStateMonad.st @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.HoareStateMonad.st))
  :named typing_PulseCore.HoareStateMonad.st))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(116,4-116,8); use=PulseCore.MemoryAlt.fsti(116,4-116,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 Prims.bool)
      (HasType @x4 (PulseCore.MemoryAlt.slprop @u1))
      (HasType @x5 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x2 @u1 @u0))
      (HasType @x6 (PulseCore.MemoryAlt.slprop @u1)))
     (HasType
      (PulseCore.MemoryAlt._PST @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u0))))
    :pattern ((PulseCore.MemoryAlt._PST @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.MemoryAlt._PST))
  :named typing_PulseCore.MemoryAlt._PST))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt._pst_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(131,4-131,22); use=PulseCore.MemoryAlt.fsti(131,4-131,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 Prims.bool)
      (HasType @x4 (PulseCore.MemoryAlt.slprop @u1))
      (HasType @x5 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x2 @u1 @u0)))
     (HasType
      (PulseCore.MemoryAlt._pst_action_except @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u0))))
    :pattern ((PulseCore.MemoryAlt._pst_action_except @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.MemoryAlt._pst_action_except))
  :named typing_PulseCore.MemoryAlt._pst_action_except))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(112,4-112,12); use=PulseCore.MemoryAlt.fsti(112,4-112,12)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.full_mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.full_mem @u0))
    :qid typing_PulseCore.MemoryAlt.full_mem))
  :named typing_PulseCore.MemoryAlt.full_mem))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.full_mem_pred; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(87,4-87,17); use=PulseCore.MemoryAlt.fst(87,4-87,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.MemoryAlt.mem @u0))
     (HasType (PulseCore.MemoryAlt.full_mem_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.full_mem_pred @u0 @x1))
    :qid typing_PulseCore.MemoryAlt.full_mem_pred))
  :named typing_PulseCore.MemoryAlt.full_mem_pred))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.interp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(41,4-41,10); use=PulseCore.MemoryAlt.fsti(41,4-41,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.MemoryAlt.slprop @u0)) (HasType @x2 (PulseCore.MemoryAlt.mem @u0)))
     (HasType (PulseCore.MemoryAlt.interp @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.interp @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.interp))
  :named typing_PulseCore.MemoryAlt.interp))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.maybe_ghost_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(29,4-29,22); use=PulseCore.MemoryAlt.fsti(29,4-29,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.bool)
      (HasType @x2 (PulseCore.MemoryAlt.mem @u0))
      (HasType @x3 (PulseCore.MemoryAlt.mem @u0)))
     (HasType (PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.MemoryAlt.maybe_ghost_action @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.MemoryAlt.maybe_ghost_action))
  :named typing_PulseCore.MemoryAlt.maybe_ghost_action))
; typing_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(124,8-124,40); use=PulseCore.MemoryAlt.fsti(124,8-124,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 @u0 @x1 @x2)
     (Tm_arrow_698f05fa2c9b5871a34421832653b1ee @u0))
    :pattern ((Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553 @u0 @x1 @x2))
    :qid typing_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553))
  :named typing_Tm_abs_3a57b4fdf1f95cba6072cbe2e8dd0553))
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
; typing_Tm_abs_54fcad44f09f4f92696378cfa45ec38e
;;; Fact-ids: Name PulseCore.MemoryAlt._PST; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(126,8-128,43); use=PulseCore.MemoryAlt.fsti(126,8-128,43)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_54fcad44f09f4f92696378cfa45ec38e @u0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_f02c55b25896d517f12e1c18f8d1d6f2 @u0 @x1 @u2))
    :pattern ((Tm_abs_54fcad44f09f4f92696378cfa45ec38e @u0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_54fcad44f09f4f92696378cfa45ec38e))
  :named typing_Tm_abs_54fcad44f09f4f92696378cfa45ec38e))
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
(push) ;; push{1
; universe local constant
(declare-fun x () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: a -> Prims.GTot (B.slprop u#(3 + a))
(declare-fun Tm_arrow_40d69fed4dd924a276e3c2f262951fad (Term Universe Universe) Term)
; kinding_Tm_arrow_40d69fed4dd924a276e3c2f262951fad
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(90,6-95,30); use=PulseCore.MemoryAlt.fst(95,10-95,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x0 @u1 @u2)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x0 @u1 @u2)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u2))))
    :qid kinding_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
  :named kinding_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(90,6-95,30); use=PulseCore.MemoryAlt.fst(95,10-95,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x2 @u3 @u4)))
    :qid PulseCore.MemoryAlt_pre_typing_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
  :named PulseCore.MemoryAlt_pre_typing_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
; interpretation_Tm_arrow_40d69fed4dd924a276e3c2f262951fad
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(90,6-95,30); use=PulseCore.MemoryAlt.fst(95,10-95,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x1 @u2 @u3))
     (and
      ;; def=PulseCore.MemoryAlt.fst(90,6-95,30); use=PulseCore.MemoryAlt.fst(95,10-95,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (PulseCore.BaseHeapSig.slprop (U_succ (U_succ (U_succ @u2))))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_40d69fed4dd924a276e3c2f262951fad.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x1 @u2 @u3)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_40d69fed4dd924a276e3c2f262951fad))
(declare-fun
 Tm_refine_1bf9653f697a0a263c819cbcbc9698e1
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(96,14-96,76); use=PulseCore.MemoryAlt.fst(96,14-96,76)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1bf9653f697a0a263c819cbcbc9698e1))
  :named refinement_kinding_Tm_refine_1bf9653f697a0a263c819cbcbc9698e1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(96,14-96,76); use=PulseCore.MemoryAlt.fst(96,14-96,76)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.MemoryAlt.fst(96,15-96,33); use=PulseCore.MemoryAlt.fst(96,15-96,33)
      (= @x4 @x5)
      ;; def=PulseCore.MemoryAlt.fst(96,37-96,75); use=PulseCore.MemoryAlt.fst(96,37-96,75)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 @x6)
         ;; def=PulseCore.MemoryAlt.fst(96,48-96,74); use=PulseCore.MemoryAlt.fst(96,48-96,74)
         (= (ApplyTT @x7 @x9) (ApplyTT @x8 @x9)))
        :qid refinement_interpretation_Tm_refine_1bf9653f697a0a263c819cbcbc9698e1.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_1bf9653f697a0a263c819cbcbc9698e1))
  :named refinement_interpretation_Tm_refine_1bf9653f697a0a263c819cbcbc9698e1))
; haseq for Tm_refine_1bf9653f697a0a263c819cbcbc9698e1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fst(96,14-96,76); use=PulseCore.MemoryAlt.fst(96,14-96,76)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_1bf9653f697a0a263c819cbcbc9698e1))
  :named haseqTm_refine_1bf9653f697a0a263c819cbcbc9698e1))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_40441caf26e82d76736f510737a08449))
  :named @kick_partial_app_40441caf26e82d76736f510737a08449))
(declare-fun Tm_refine_447df3187c4dba5626bf2ae340336de4 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u0 @x1 @x2)
     (Tm_type (U_succ (U_unif 137))))
    :pattern
     ((HasType
       (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u0 @x1 @x2)
       (Tm_type (U_succ (U_unif 137)))))
    :qid refinement_kinding_Tm_refine_447df3187c4dba5626bf2ae340336de4))
  :named refinement_kinding_Tm_refine_447df3187c4dba5626bf2ae340336de4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.full_mem (U_succ (U_succ (U_succ @u2)))))
      ;; def=PulseCore.BaseHeapSig.fsti(94,8-94,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(94,8-94,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
       (ApplyTT
        (ApplyTT
         (PulseCore.BaseHeapSig.interp@tok (U_succ (U_succ (U_succ @u2))))
         (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ @u2))) @x3 @x4))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_447df3187c4dba5626bf2ae340336de4))
  :named refinement_interpretation_Tm_refine_447df3187c4dba5626bf2ae340336de4))
; haseq for Tm_refine_447df3187c4dba5626bf2ae340336de4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,17); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_succ (U_unif 137)) (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 137))
       (PulseCore.BaseHeapSig.full_mem (U_succ (U_succ (U_succ @u0)))))))
    :pattern
     ((Valid
       (Prims.hasEq (U_succ (U_unif 137)) (Tm_refine_447df3187c4dba5626bf2ae340336de4 @u0 @x1 @x2))))
    :qid haseqTm_refine_447df3187c4dba5626bf2ae340336de4))
  :named haseqTm_refine_447df3187c4dba5626bf2ae340336de4))



(declare-fun
 Tm_refine_e1d37d0860f3f3f40642194bb9172f71
 (Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u0 (U_succ (U_succ (U_succ (U_succ @u1)))))))
    :pattern
     ((HasType
       (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u0 (U_succ (U_succ (U_succ (U_succ @u1))))))))
    :qid refinement_kinding_Tm_refine_e1d37d0860f3f3f40642194bb9172f71))
  :named refinement_kinding_Tm_refine_e1d37d0860f3f3f40642194bb9172f71))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        (U_succ (U_succ (U_succ (U_succ @u3))))
        @x6
        (PulseCore.MemoryAlt.full_mem @u3)))
      ;; def=PulseCore.MemoryAlt.fsti(126,8-126,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(126,8-126,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
       (PulseCore.MemoryAlt.maybe_ghost_action
        @u3
        @x4
        @x5
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         @u2
         (U_succ (U_succ (U_succ (U_succ @u3))))
         @x6
         (PulseCore.MemoryAlt.full_mem @u3)
         @x1)))
      ;; def=PulseCore.MemoryAlt.fsti(127,8-127,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(127,8-127,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
       (PulseCore.MemoryAlt.interp @u3 (PulseCore.MemoryAlt.star @u3 @x7 @x8) @x5))
      ;; def=PulseCore.MemoryAlt.fsti(128,8-128,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(128,8-128,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
       (PulseCore.MemoryAlt.interp
        @u3
        (PulseCore.MemoryAlt.star
         @u3
         (ApplyTT
          @x9
          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
           @u2
           (U_succ (U_succ (U_succ (U_succ @u3))))
           @x6
           (PulseCore.MemoryAlt.full_mem @u3)
           @x1))
         @x8)
        (FStar.Pervasives.Native.__proj__Mktuple2__item___2
         @u2
         (U_succ (U_succ (U_succ (U_succ @u3))))
         @x6
         (PulseCore.MemoryAlt.full_mem @u3)
         @x1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_e1d37d0860f3f3f40642194bb9172f71))
  :named refinement_interpretation_Tm_refine_e1d37d0860f3f3f40642194bb9172f71))
; haseq for Tm_refine_e1d37d0860f3f3f40642194bb9172f71
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.MemoryAlt.fst(99,18-99,30)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 (U_succ (U_succ (U_succ (U_succ @u1)))))
       (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid
      (Prims.hasEq
       (U_max @u0 (U_succ (U_succ (U_succ (U_succ @u1)))))
       (FStar.Pervasives.Native.tuple2
        @u0
        (U_succ (U_succ (U_succ (U_succ @u1))))
        @x4
        (PulseCore.MemoryAlt.full_mem @u1)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 (U_succ (U_succ (U_succ (U_succ @u1)))))
        (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_e1d37d0860f3f3f40642194bb9172f71))
  :named haseqTm_refine_e1d37d0860f3f3f40642194bb9172f71))


; Encoding query formula : forall (a: Type u#x)
;   (mg: Prims.bool)
;   (pre': PulseCore.MemoryAlt.slprop u#a)
;   (post': (_: a -> Prims.Tot (PulseCore.MemoryAlt.slprop u#a)))
;   (pre: PulseCore.BaseHeapSig.slprop u#(3 + a))
;   (post: (_: a -> Prims.GTot (PulseCore.BaseHeapSig.slprop u#(3 + a))))
;   (_:
;   Prims.squash (Prims.eq2 u#(4 + a) #(PulseCore.BaseHeapSig.slprop u#(3 + a)) pre pre' /\
;       (forall (x: a).
;           Prims.eq2 u#(4 + a) #(PulseCore.BaseHeapSig.slprop u#(3 + a)) (post x) (post' x))))
;   (act: PulseCore.MemoryAlt._pst_action_except u#x u#a a mg pre' post').
;   (* - Could not prove post-condition *)
;   forall (frame: PulseCore.BaseHeapSig.slprop u#(3 + a)).
;     (* - Could not prove post-condition *)
;     forall (m0:
;       s0:
;       PulseCore.BaseHeapSig.full_mem u#(3 + a)
;         {PulseCore.BaseHeapSig.interp u#(3 + a) (PulseCore.BaseHeapSig.star u#(3 + a) pre frame) s0})
;     .
;       (* - Could not prove post-condition *)
;       (PulseCore.BaseHeapSig.full_mem_pred u#(3 + a) m0 /\
;         PulseCore.BaseHeapSig.interp u#(3 + a) (PulseCore.BaseHeapSig.star u#(3 + a) pre frame) m0 ==>
;         PulseCore.MemoryAlt.full_mem_pred u#a m0 /\
;         PulseCore.MemoryAlt.interp u#a (PulseCore.MemoryAlt.star u#a pre' frame) m0) /\
;       (forall (any_result:
;           s0:
;           PulseCore.BaseHeapSig.full_mem u#(3 + a)
;             { PulseCore.BaseHeapSig.interp u#(3 + a)
;                 (PulseCore.BaseHeapSig.star u#(3 + a) pre frame)
;                 s0 }).
;           Prims.eq2 u#(4 + a)
;             #(s0:
;               PulseCore.MemoryAlt.full_mem u#a
;                 {PulseCore.MemoryAlt.interp u#a (PulseCore.MemoryAlt.star u#a pre' frame) s0})
;             m0
;             any_result ==>
;           (forall (any_result:
;               res:
;               (a & PulseCore.MemoryAlt.full_mem u#a)
;                 { PulseCore.MemoryAlt.maybe_ghost_action u#a
;                     mg
;                     m0
;                     (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) res) /\
;                   PulseCore.MemoryAlt.interp u#a (PulseCore.MemoryAlt.star u#a pre' frame) m0 /\
;                   PulseCore.MemoryAlt.interp u#a
;                     (PulseCore.MemoryAlt.star u#a
;                         (post' (Mktuple2?._1 u#x
;                                 u#(4 + a)
;                                 #a
;                                 #(PulseCore.MemoryAlt.full_mem u#a)
;                                 res))
;                         frame)
;                     (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) res) }).
;               Prims.eq2 u#(max (4 + a) x)
;                 #(res:
;                   (a & PulseCore.MemoryAlt.full_mem u#a)
;                     { PulseCore.MemoryAlt.maybe_ghost_action u#a
;                         mg
;                         m0
;                         (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) res) /\
;                       PulseCore.MemoryAlt.interp u#a (PulseCore.MemoryAlt.star u#a pre' frame) m0 /\
;                       PulseCore.MemoryAlt.interp u#a
;                         (PulseCore.MemoryAlt.star u#a
;                             (post' (Mktuple2?._1 u#x
;                                     u#(4 + a)
;                                     #a
;                                     #(PulseCore.MemoryAlt.full_mem u#a)
;                                     res))
;                             frame)
;                         (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) res) })
;                 (act frame m0)
;                 any_result ==>
;               PulseCore.MemoryAlt.maybe_ghost_action u#a
;                 mg
;                 m0
;                 (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) (act frame m0)) /\
;               PulseCore.MemoryAlt.interp u#a (PulseCore.MemoryAlt.star u#a pre' frame) m0 /\
;               PulseCore.MemoryAlt.interp u#a
;                 (PulseCore.MemoryAlt.star u#a
;                     (post' (Mktuple2?._1 u#x
;                             u#(4 + a)
;                             #a
;                             #(PulseCore.MemoryAlt.full_mem u#a)
;                             (act frame m0)))
;                     frame)
;                 (Mktuple2?._2 u#x u#(4 + a) #a #(PulseCore.MemoryAlt.full_mem u#a) (act frame m0)) ==>
;               PulseCore.BaseHeapSig.maybe_ghost_action u#(3 + a)
;                 mg
;                 m0
;                 (Mktuple2?._2 u#x
;                     u#(4 + a)
;                     #a
;                     #(PulseCore.BaseHeapSig.full_mem u#(3 + a))
;                     (act frame m0)) /\
;               PulseCore.BaseHeapSig.interp u#(3 + a)
;                 (PulseCore.BaseHeapSig.star u#(3 + a) pre frame)
;                 m0 /\
;               PulseCore.BaseHeapSig.interp u#(3 + a)
;                 (PulseCore.BaseHeapSig.star u#(3 + a)
;                     (post (Mktuple2?._1 u#x
;                             u#(4 + a)
;                             #a
;                             #(PulseCore.BaseHeapSig.full_mem u#(3 + a))
;                             (act frame m0)))
;                     frame)
;                 (Mktuple2?._2 u#x
;                     u#(4 + a)
;                     #a
;                     #(PulseCore.BaseHeapSig.full_mem u#(3 + a))
;                     (act frame m0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let coerce_action_back’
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
       (HasType @x0 (Tm_type x))
       (HasType @x1 Prims.bool)
       (HasType @x2 (PulseCore.MemoryAlt.slprop a))
       (HasType @x3 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x0 a x))
       (HasType @x4 (PulseCore.BaseHeapSig.slprop (U_succ (U_succ (U_succ a)))))
       (HasType @x5 (Tm_arrow_40d69fed4dd924a276e3c2f262951fad @x0 a x))
       (HasType @x6 (Tm_refine_1bf9653f697a0a263c819cbcbc9698e1 a x @x4 @x2 @x0 @x5 @x3))
       (HasType @x7 (PulseCore.MemoryAlt._pst_action_except x a @x0 @x1 @x2 @x3)))
      ;; def=PulseCore.MemoryAlt.fst(99,2-99,30); use=PulseCore.MemoryAlt.fst(99,2-99,30)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (PulseCore.BaseHeapSig.slprop (U_succ (U_succ (U_succ a)))))
         ;; def=PulseCore.MemoryAlt.fst(99,18-99,30); use=PulseCore.MemoryAlt.fst(99,18-99,30)
         (forall ((@x9 Term))
          (! (implies
            (HasType @x9 (Tm_refine_447df3187c4dba5626bf2ae340336de4 a @x4 @x8))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.MemoryAlt.fst(99,18-99,30)
            (and
             (implies
              ;; def=PulseCore.BaseHeapSig.fsti(82,23-94,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
              (and
               ;; def=PulseCore.BaseHeapSig.fsti(82,23-82,38); use=PulseCore.MemoryAlt.fst(99,28-99,30)
               (Valid
                ;; def=PulseCore.BaseHeapSig.fsti(82,23-82,38); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                (PulseCore.BaseHeapSig.full_mem_pred (U_succ (U_succ (U_succ a))) @x9))
               ;; def=PulseCore.BaseHeapSig.fsti(94,8-94,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
               (Valid
                ;; def=PulseCore.BaseHeapSig.fsti(94,8-94,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                (ApplyTT
                 (ApplyTT
                  (PulseCore.BaseHeapSig.interp@tok (U_succ (U_succ (U_succ a))))
                  (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ a))) @x4 @x8))
                 @x9)))
              ;; def=PulseCore.HoareStateMonad.fsti(28,9-28,15); use=PulseCore.MemoryAlt.fst(99,28-99,30)
              (and
               ;; def=PulseCore.MemoryAlt.fsti(112,21-112,36); use=PulseCore.MemoryAlt.fst(99,28-99,30)
               (or
                label_1
                ;; def=PulseCore.MemoryAlt.fsti(112,21-112,36); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fsti(112,21-112,36); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                 (PulseCore.MemoryAlt.full_mem_pred a @x9)))
               ;; def=PulseCore.MemoryAlt.fsti(124,8-124,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
               (or
                label_2
                ;; def=PulseCore.MemoryAlt.fsti(124,8-124,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                (Valid
                 ;; def=PulseCore.MemoryAlt.fsti(124,8-124,40); use=PulseCore.MemoryAlt.fst(99,28-99,30)
                 (PulseCore.MemoryAlt.interp a (PulseCore.MemoryAlt.star a @x2 @x8) @x9)))))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fst(99,18-99,30)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 (Tm_refine_447df3187c4dba5626bf2ae340336de4 a @x4 @x8))
                 ;; def=PulseCore.HoareStateMonad.fsti(28,2-28,4); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                 (= @x9 @x10))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                (forall ((@x11 Term))
                 (! (implies
                   (and
                    (HasType
                     @x11
                     (Tm_refine_e1d37d0860f3f3f40642194bb9172f71 x a @x1 @x9 @x0 @x2 @x8 @x3))
                    ;; def=PulseCore.HoareStateMonad.fsti(29,7-33,5); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (= (ApplyTT (ApplyTT @x7 @x8) @x9) @x11)
                    ;; def=PulseCore.MemoryAlt.fsti(126,8-126,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (Valid
                     ;; def=PulseCore.MemoryAlt.fsti(126,8-126,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (PulseCore.MemoryAlt.maybe_ghost_action
                      a
                      @x1
                      @x9
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       x
                       (U_succ (U_succ (U_succ (U_succ a))))
                       @x0
                       (PulseCore.MemoryAlt.full_mem a)
                       (ApplyTT (ApplyTT @x7 @x8) @x9))))
                    ;; def=PulseCore.MemoryAlt.fsti(127,8-127,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (Valid
                     ;; def=PulseCore.MemoryAlt.fsti(127,8-127,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (PulseCore.MemoryAlt.interp a (PulseCore.MemoryAlt.star a @x2 @x8) @x9))
                    ;; def=PulseCore.MemoryAlt.fsti(128,8-128,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (Valid
                     ;; def=PulseCore.MemoryAlt.fsti(128,8-128,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (PulseCore.MemoryAlt.interp
                      a
                      (PulseCore.MemoryAlt.star
                       a
                       (ApplyTT
                        @x3
                        (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                         x
                         (U_succ (U_succ (U_succ (U_succ a))))
                         @x0
                         (PulseCore.MemoryAlt.full_mem a)
                         (ApplyTT (ApplyTT @x7 @x8) @x9)))
                       @x8)
                      (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                       x
                       (U_succ (U_succ (U_succ (U_succ a))))
                       @x0
                       (PulseCore.MemoryAlt.full_mem a)
                       (ApplyTT (ApplyTT @x7 @x8) @x9)))))
                   ;; def=PulseCore.BaseHeapSig.fsti(96,8-98,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                   (and
                    ;; def=PulseCore.BaseHeapSig.fsti(96,8-96,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (or
                     label_3
                     ;; def=PulseCore.BaseHeapSig.fsti(96,8-96,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(96,8-96,44); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                      (PulseCore.BaseHeapSig.maybe_ghost_action
                       (U_succ (U_succ (U_succ a)))
                       @x1
                       @x9
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        x
                        (U_succ (U_succ (U_succ (U_succ a))))
                        @x0
                        (PulseCore.BaseHeapSig.full_mem (U_succ (U_succ (U_succ a))))
                        (ApplyTT (ApplyTT @x7 @x8) @x9)))))
                    ;; def=PulseCore.BaseHeapSig.fsti(97,8-97,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (or
                     label_4
                     ;; def=PulseCore.BaseHeapSig.fsti(97,8-97,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(97,8-97,40); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                      (ApplyTT
                       (ApplyTT
                        (PulseCore.BaseHeapSig.interp@tok (U_succ (U_succ (U_succ a))))
                        (PulseCore.BaseHeapSig.star (U_succ (U_succ (U_succ a))) @x4 @x8))
                       @x9)))
                    ;; def=PulseCore.BaseHeapSig.fsti(98,8-98,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                    (or
                     label_5
                     ;; def=PulseCore.BaseHeapSig.fsti(98,8-98,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                     (Valid
                      ;; def=PulseCore.BaseHeapSig.fsti(98,8-98,43); use=PulseCore.MemoryAlt.fst(99,18-99,30)
                      (ApplyTT
                       (ApplyTT
                        (PulseCore.BaseHeapSig.interp@tok (U_succ (U_succ (U_succ a))))
                        (PulseCore.BaseHeapSig.star
                         (U_succ (U_succ (U_succ a)))
                         (ApplyTT
                          @x5
                          (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                           x
                           (U_succ (U_succ (U_succ (U_succ a))))
                           @x0
                           (PulseCore.BaseHeapSig.full_mem (U_succ (U_succ (U_succ a))))
                           (ApplyTT (ApplyTT @x7 @x8) @x9)))
                         @x8))
                       (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                        x
                        (U_succ (U_succ (U_succ (U_succ a))))
                        @x0
                        (PulseCore.BaseHeapSig.full_mem (U_succ (U_succ (U_succ a))))
                        (ApplyTT (ApplyTT @x7 @x8) @x9)))))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.MemoryAlt.coerce_action_back, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.non_info (Universe Term) Term)
(declare-fun PulseCore.MemoryAlt.pst_ghost_action_except (Universe Universe Term Term Term) Term)
; x: erased u#uu___76 a -> Prims.Tot (y: a{eq2 u#uu___76 #a (reveal u#uu___76 #a x) y})
(declare-fun Tm_arrow_dccb8a1423389f665874b82c5e9107fe (Universe Term) Term)
(declare-fun Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.coerce_action_back; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_82cda9c3a2ccd4a4f60a6a39f0d26e6a))
  :named @kick_partial_app_82cda9c3a2ccd4a4f60a6a39f0d26e6a))
; interpretation_Tm_arrow_dccb8a1423389f665874b82c5e9107fe
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,19-148,51); use=PulseCore.MemoryAlt.fsti(148,19-148,51)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dccb8a1423389f665874b82c5e9107fe @u1 @x2))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(148,19-148,51); use=PulseCore.MemoryAlt.fsti(148,19-148,51)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_dccb8a1423389f665874b82c5e9107fe.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dccb8a1423389f665874b82c5e9107fe @u1 @x2)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_dccb8a1423389f665874b82c5e9107fe))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_dccb8a1423389f665874b82c5e9107fe))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for PulseCore.MemoryAlt.non_info
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,4-148,12); use=PulseCore.MemoryAlt.fsti(148,4-148,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.MemoryAlt.non_info @u0 @x1) (Tm_arrow_dccb8a1423389f665874b82c5e9107fe @u0 @x1))
    :pattern ((PulseCore.MemoryAlt.non_info @u0 @x1))
    :qid equation_PulseCore.MemoryAlt.non_info))
  :named equation_PulseCore.MemoryAlt.non_info))
; Equation for PulseCore.MemoryAlt.pst_ghost_action_except
;;; Fact-ids: Name PulseCore.MemoryAlt.pst_ghost_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(142,4-142,27); use=PulseCore.MemoryAlt.fsti(142,4-142,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.MemoryAlt.pst_ghost_action_except @u0 @u1 @x2 @x3 @x4)
     (PulseCore.MemoryAlt._pst_action_except @u0 @u1 @x2 (BoxBool true) @x3 @x4))
    :pattern ((PulseCore.MemoryAlt.pst_ghost_action_except @u0 @u1 @x2 @x3 @x4))
    :qid equation_PulseCore.MemoryAlt.pst_ghost_action_except))
  :named equation_PulseCore.MemoryAlt.pst_ghost_action_except))
; haseq for Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,31-148,51); use=PulseCore.MemoryAlt.fsti(148,31-148,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u0 @x1 @x2))))
    :qid haseqTm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
  :named haseqTm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
; kinding_Tm_arrow_dccb8a1423389f665874b82c5e9107fe
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,19-148,51); use=PulseCore.MemoryAlt.fsti(148,19-148,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_dccb8a1423389f665874b82c5e9107fe @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_dccb8a1423389f665874b82c5e9107fe @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_dccb8a1423389f665874b82c5e9107fe))
  :named kinding_Tm_arrow_dccb8a1423389f665874b82c5e9107fe))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,31-148,51); use=PulseCore.MemoryAlt.fsti(148,31-148,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(148,37-148,50); use=PulseCore.MemoryAlt.fsti(148,37-148,50)
      (= (FStar.Ghost.reveal @u2 @x3 @x4) @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
  :named refinement_interpretation_Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,31-148,51); use=PulseCore.MemoryAlt.fsti(148,31-148,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
  :named refinement_kinding_Tm_refine_a56c79d1851cc0e37ea761ac45fe2aca))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.non_info; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(148,4-148,12); use=PulseCore.MemoryAlt.fsti(148,4-148,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.MemoryAlt.non_info @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.MemoryAlt.non_info @u0 @x1))
    :qid typing_PulseCore.MemoryAlt.non_info))
  :named typing_PulseCore.MemoryAlt.non_info))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.pst_ghost_action_except; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(142,4-142,27); use=PulseCore.MemoryAlt.fsti(142,4-142,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (PulseCore.MemoryAlt.slprop @u1))
      (HasType @x4 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x2 @u1 @u0)))
     (HasType
      (PulseCore.MemoryAlt.pst_ghost_action_except @u0 @u1 @x2 @x3 @x4)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ @u1)))) @u0))))
    :pattern ((PulseCore.MemoryAlt.pst_ghost_action_except @u0 @u1 @x2 @x3 @x4))
    :qid typing_PulseCore.MemoryAlt.pst_ghost_action_except))
  :named typing_PulseCore.MemoryAlt.pst_ghost_action_except))
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
; universe local constant
(declare-fun uu___42 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type u#uu___41)
;   (p: PulseCore.MemoryAlt.slprop u#uu___42)
;   (q: (_: a -> Prims.Tot (PulseCore.MemoryAlt.slprop u#uu___42)))
;   (ni_a: PulseCore.MemoryAlt.non_info u#uu___41 a)
;   (f:
;   FStar.Ghost.erased u#(max uu___41 (4 + uu___42))
;     (PulseCore.MemoryAlt.pst_ghost_action_except u#uu___41 u#uu___42 a p q)).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.Ghost.erased u#uu___41 a) (y: a).
;     Prims.eq2 u#uu___41 #a (FStar.Ghost.reveal u#uu___41 #a x) y ==>
;     Prims.eq2 u#uu___41 #a y (FStar.Ghost.reveal u#uu___41 #a x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_ghost’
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
       (HasType @x0 (Tm_type uu___41))
       (HasType @x1 (PulseCore.MemoryAlt.slprop uu___42))
       (HasType @x2 (Tm_arrow_4f8a0125ae5e0039335f7236c46e0d59 @x0 uu___42 uu___41))
       (HasType @x3 (PulseCore.MemoryAlt.non_info uu___41 @x0))
       (HasType
        @x4
        (FStar.Ghost.erased
         (U_max uu___41 (U_succ (U_succ (U_succ (U_succ uu___42)))))
         (PulseCore.MemoryAlt.pst_ghost_action_except uu___41 uu___42 @x0 @x1 @x2))))
      ;; def=PulseCore.MemoryAlt.fst(109,39-109,43); use=PulseCore.MemoryAlt.fst(109,39-109,43)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Ghost.erased uu___41 @x0))
          (HasType @x6 @x0)
          ;; def=PulseCore.MemoryAlt.fsti(148,37-148,50); use=PulseCore.MemoryAlt.fst(109,39-109,43)
          (= (FStar.Ghost.reveal uu___41 @x0 @x5) @x6))
         ;; def=PulseCore.BaseHeapSig.fsti(17,60-17,73); use=PulseCore.MemoryAlt.fst(109,39-109,43)
         (or
          label_1
          ;; def=PulseCore.BaseHeapSig.fsti(17,60-17,73); use=PulseCore.MemoryAlt.fst(109,39-109,43)
          (= @x6 (FStar.Ghost.reveal uu___41 @x0 @x5))))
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

; QUERY ID: (PulseCore.MemoryAlt.lift_ghost, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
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
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___166 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fsti(166,2-166,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named refinement_kinding_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fsti(166,2-166,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ (U_succ (U_succ @u2))) @x3))
      ;; def=PulseCore.MemoryAlt.fsti(166,27-166,47); use=PulseCore.MemoryAlt.fsti(166,27-166,47)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(166,27-166,47); use=PulseCore.MemoryAlt.fsti(166,27-166,47)
       (FStar.PCM.composable
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named refinement_interpretation_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
; haseq for Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fsti(166,2-166,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (FStar.Ghost.erased (U_succ (U_succ (U_succ @u0))) @x1))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named haseqTm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
; Encoding query formula : forall (a: Type u#(3 + uu___166))
;   (pcm: FStar.PCM.pcm u#(3 + uu___166) a)
;   (r: PulseCore.MemoryAlt.ref u#uu___166 a pcm)
;   (v0: FStar.Ghost.erased u#(3 + uu___166) a)
;   (v1:
;   FStar.Ghost.erased u#(3 + uu___166) a
;     { FStar.PCM.composable u#(3 + uu___166)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v1) })
;   (any_result: a).
;   Prims.eq2 u#(3 + uu___166) #a (FStar.Ghost.reveal u#(3 + uu___166) #a v0) any_result ==>
;   (forall (any_result: a).
;       Prims.eq2 u#(3 + uu___166) #a (FStar.Ghost.reveal u#(3 + uu___166) #a v1) any_result ==>
;       FStar.PCM.composable u#(3 + uu___166)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.split_action’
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
   ;; def=PulseCore.MemoryAlt.fsti(161,0-169,45); use=PulseCore.MemoryAlt.fsti(161,0-169,45)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___166)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___166))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ref uu___166 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___166))) @x0))
       (HasType @x4 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 uu___166 @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.MemoryAlt.fsti(162,6-169,45)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(162,6-169,45)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.MemoryAlt.fsti(168,19-168,29)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(168,27-168,29)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(168,27-168,29)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(168,27-168,29)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ uu___166)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.MemoryAlt.split_action, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___162 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type u#(3 + uu___162))
;   (pcm: FStar.PCM.pcm u#(3 + uu___162) a)
;   (r: PulseCore.MemoryAlt.ref u#uu___162 a pcm)
;   (v0: FStar.Ghost.erased u#(3 + uu___162) a)
;   (v1: FStar.Ghost.erased u#(3 + uu___162) a)
;   (_:
;   Prims.squash (FStar.PCM.composable u#(3 + uu___162)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___162) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___162) #a v1))).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     Prims.eq2 u#(3 + uu___162) #a (FStar.Ghost.reveal u#(3 + uu___162) #a v0) any_result ==>
;     (forall (any_result: a).
;         Prims.eq2 u#(3 + uu___162) #a (FStar.Ghost.reveal u#(3 + uu___162) #a v1) any_result ==>
;         FStar.PCM.composable u#(3 + uu___162)
;           #a
;           pcm
;           (FStar.Ghost.reveal u#(3 + uu___162) #a v0)
;           (FStar.Ghost.reveal u#(3 + uu___162) #a v1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.gather_action’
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
   ;; def=PulseCore.MemoryAlt.fsti(172,0-180,38); use=PulseCore.MemoryAlt.fsti(172,0-180,38)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___162)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ref uu___162 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ uu___162)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(180,14-180,37)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.MemoryAlt.fsti(180,14-180,37)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(180,14-180,37)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.MemoryAlt.fsti(180,24-180,36)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(180,34-180,36)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(180,34-180,36)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(180,34-180,36)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ uu___162)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.MemoryAlt.gather_action, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_compatible (Universe Term Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Tm_abs_5e34088d98854349f5dae273d3b32bf5 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.alloc_action; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0b07e98a70caf0d0c7e3353a3e5f9ebe))
  :named @kick_partial_app_0b07e98a70caf0d0c7e3353a3e5f9ebe))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
  :named @kick_partial_app_2ac233f1c6cee97e3f786bdcb19aafc3))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.read; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
  :named @kick_partial_app_794e59a8c3f07151669821a9246cf45f))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.ghost_extend; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
  :named @kick_partial_app_c39076fa290e29366cca205f10ef6c9e))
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
;;; Fact-ids: Name PulseCore.Heap2.ghost_read; Namespace PulseCore.Heap2
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
  :named @kick_partial_app_e868b1b2bbc93b3dfd243e3dd043f84b))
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
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.PCM.frame_compatible))
  :named defn_equation_FStar.PCM.frame_compatible))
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
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid equation_FStar.PCM.frame_compatible.1)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.PCM.frame_compatible))
  :named equation_FStar.PCM.frame_compatible))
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
; interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)))
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 @x6 @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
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
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
  :named l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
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
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1))
     (HasType (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.PCM.frame_compatible))
  :named typing_FStar.PCM.frame_compatible))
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
; typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___249 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fsti(190,22-190,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named refinement_kinding_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fsti(190,22-190,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fsti(190,26-190,42)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fsti(190,26-190,42)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named refinement_interpretation_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
; haseq for Tm_refine_3c587af58bc3d9d266ec721b3244b9b5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fsti(190,22-190,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named haseqTm_refine_3c587af58bc3d9d266ec721b3244b9b5))
(declare-fun Tm_refine_92f22eda2a1307e7153057b941c4947b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fsti(191,30-192,70)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_92f22eda2a1307e7153057b941c4947b))
  :named refinement_kinding_Tm_refine_92f22eda2a1307e7153057b941c4947b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fsti(191,30-192,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92f22eda2a1307e7153057b941c4947b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(191,35-191,51); use=PulseCore.MemoryAlt.fsti(191,35-191,51)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(191,35-191,51); use=PulseCore.MemoryAlt.fsti(191,35-191,51)
       (FStar.PCM.compatible (U_succ (U_succ (U_succ @u2))) @x3 @x4 @x1 @x5))
      ;; def=PulseCore.MemoryAlt.fsti(192,34-192,68); use=PulseCore.MemoryAlt.fsti(192,34-192,68)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(192,34-192,68); use=PulseCore.MemoryAlt.fsti(192,34-192,68)
       (FStar.PCM.frame_compatible (U_succ (U_succ (U_succ @u2))) @x3 @x4 @x6 @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_92f22eda2a1307e7153057b941c4947b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_92f22eda2a1307e7153057b941c4947b))
  :named refinement_interpretation_Tm_refine_92f22eda2a1307e7153057b941c4947b))
; haseq for Tm_refine_92f22eda2a1307e7153057b941c4947b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fsti(191,30-192,70)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_92f22eda2a1307e7153057b941c4947b))
  :named haseqTm_refine_92f22eda2a1307e7153057b941c4947b))
; v: a{compatible u#(3 + uu___249) #a p (reveal u#(3 + uu___249) #a x) v}   -> Prims.GTot     (y: a{compatible u#(3 + uu___249) #a p y v /\ frame_compatible u#(3 + uu___249) #a p x v y})
(declare-fun Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fsti(190,22-192,70)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
  :named kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fsti(190,22-192,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u2 @x3 @x4 @x5)))
    :qid PulseCore.MemoryAlt_pre_typing_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
  :named PulseCore.MemoryAlt_pre_typing_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
; interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fsti(190,22-192,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u1 @x2 @x3 @x4))
     ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fsti(190,22-192,70)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_92f22eda2a1307e7153057b941c4947b @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u1 @x2 @x3 @x4)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
  :named PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
  :named @kick_partial_app_0188c35ba3956c60a28b023493638fb7))
(declare-fun Tm_refine_aa6fe55942e988f37b406fd03e8e04ee (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named refinement_kinding_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        @x1))
      ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ @u2)))) @x3)
         @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named refinement_interpretation_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
; haseq for Tm_refine_aa6fe55942e988f37b406fd03e8e04ee
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fsti(193,2-193,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named haseqTm_refine_aa6fe55942e988f37b406fd03e8e04ee))

; Encoding query formula : forall (a: Type u#(3 + uu___249))
;   (p: FStar.PCM.pcm u#(3 + uu___249) a)
;   (r: PulseCore.MemoryAlt.ref u#uu___249 a p)
;   (x: FStar.Ghost.erased u#(3 + uu___249) a)
;   (f:
;   (v: a{FStar.PCM.compatible u#(3 + uu___249) #a p (FStar.Ghost.reveal u#(3 + uu___249) #a x) v}
;       -> Prims.GTot
;         (y:
;           a
;             { FStar.PCM.compatible u#(3 + uu___249) #a p y v /\
;               FStar.PCM.frame_compatible u#(3 + uu___249) #a p x v y })))
;   (v:
;   a
;     { FStar.PCM.compatible u#(3 + uu___249) #a p (FStar.Ghost.reveal u#(3 + uu___249) #a x) v /\
;       Mkpcm?.refine u#(3 + uu___249) #a p v }).
;   (* - Could not prove post-condition *)
;   FStar.PCM.compatible u#(3 + uu___249) #a p (FStar.Ghost.reveal u#(3 + uu___249) #a x) v /\
;   Mkpcm?.refine u#(3 + uu___249) #a p v ==>
;   FStar.PCM.compatible u#(3 + uu___249) #a p (FStar.Ghost.reveal u#(3 + uu___249) #a x) v
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.select_refine’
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
   ;; def=PulseCore.MemoryAlt.fsti(187,0-195,29); use=PulseCore.MemoryAlt.fsti(187,0-195,29)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___249)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___249))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ref uu___249 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___249))) @x0))
       (HasType @x4 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 uu___249 @x0 @x1 @x3))
       (HasType @x5 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___249 @x0 @x1 @x3))
       ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
       (Valid
        ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ uu___249)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___249))) @x0 @x3)
         @x5))
       ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
       (Valid
        ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ uu___249))))
           @x0)
          @x1)
         @x5)))
      ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
      (or
       label_1
       ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
       (Valid
        ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fsti(195,26-195,27)
        (FStar.PCM.compatible
         (U_succ (U_succ (U_succ uu___249)))
         @x0
         @x1
         (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___249))) @x0 @x3)
         @x5))))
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

; QUERY ID: (PulseCore.MemoryAlt.select_refine, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.core_ghost_ref () Term)
(declare-fun PulseCore.Heap2.core_ghost_ref () Term)
(declare-fun PulseCore.MemoryAlt.core_ghost_ref () Term)
(declare-fun PulseCore.MemoryAlt.ghost_ref (Universe Term Term) Term)
; v: a{compatible u#(3 + uu___150) #a p (reveal u#(3 + uu___150) #a x) v}   -> Prims.GTot     (y: a{compatible u#(3 + uu___150) #a p y v /\ frame_compatible u#(3 + uu___150) #a p x v y})
(declare-fun Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 (Universe Term Term Term) Term)
(declare-fun Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 (Universe Term Term Term) Term)
(declare-fun Tm_refine_92f22eda2a1307e7153057b941c4947b (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_aa6fe55942e988f37b406fd03e8e04ee (Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.ghost_alloc; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_111547d26825f3349cd76a85f1440a49))
  :named @kick_partial_app_111547d26825f3349cd76a85f1440a49))
; kick_partial_app
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_80479b71107a9afb50209cdaecf47fec))
  :named @kick_partial_app_80479b71107a9afb50209cdaecf47fec))
; interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u1 @x2 @x3 @x4))
     ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_92f22eda2a1307e7153057b941c4947b @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u1 @x2 @x3 @x4)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
  :named PulseCore.MemoryAlt_interpretation_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
; Equation for PulseCore.BaseHeapSig.core_ghost_ref
;;; Fact-ids: Name PulseCore.BaseHeapSig.core_ghost_ref; Namespace PulseCore.BaseHeapSig
(assert
 (! (= PulseCore.BaseHeapSig.core_ghost_ref PulseCore.Heap2.core_ghost_ref)
  :named equation_PulseCore.BaseHeapSig.core_ghost_ref))
; Equation for PulseCore.MemoryAlt.core_ghost_ref
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ghost_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (= PulseCore.MemoryAlt.core_ghost_ref PulseCore.BaseHeapSig.core_ghost_ref)
  :named equation_PulseCore.MemoryAlt.core_ghost_ref))
; Equation for PulseCore.MemoryAlt.ghost_ref
;;; Fact-ids: Name PulseCore.MemoryAlt.ghost_ref; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(215,4-215,13); use=PulseCore.MemoryAlt.fsti(215,4-215,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.MemoryAlt.ghost_ref @u0 @x1 @x2) PulseCore.MemoryAlt.core_ghost_ref)
    :pattern ((PulseCore.MemoryAlt.ghost_ref @u0 @x1 @x2))
    :qid equation_PulseCore.MemoryAlt.ghost_ref))
  :named equation_PulseCore.MemoryAlt.ghost_ref))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.core_ghost_ref; Namespace PulseCore.BaseHeapSig
(assert
 (! (HasType PulseCore.BaseHeapSig.core_ghost_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.BaseHeapSig.core_ghost_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.core_ghost_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ghost_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.Heap2.core_ghost_ref))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ghost_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (HasType PulseCore.MemoryAlt.core_ghost_ref (Tm_type U_zero))
  :named function_token_typing_PulseCore.MemoryAlt.core_ghost_ref))
; haseq for Tm_refine_3c587af58bc3d9d266ec721b3244b9b5
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named haseqTm_refine_3c587af58bc3d9d266ec721b3244b9b5))
; haseq for Tm_refine_92f22eda2a1307e7153057b941c4947b
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_92f22eda2a1307e7153057b941c4947b))
  :named haseqTm_refine_92f22eda2a1307e7153057b941c4947b))
; haseq for Tm_refine_aa6fe55942e988f37b406fd03e8e04ee
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_succ (U_succ @u0))) @x1)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named haseqTm_refine_aa6fe55942e988f37b406fd03e8e04ee))
; kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
  :named kinding_Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fst(117,4-117,17)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(190,26-190,42); use=PulseCore.MemoryAlt.fst(117,4-117,17)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named refinement_interpretation_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92f22eda2a1307e7153057b941c4947b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(191,35-191,51); use=PulseCore.MemoryAlt.fst(117,4-117,17)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(191,35-191,51); use=PulseCore.MemoryAlt.fst(117,4-117,17)
       (FStar.PCM.compatible (U_succ (U_succ (U_succ @u2))) @x3 @x4 @x1 @x5))
      ;; def=PulseCore.MemoryAlt.fsti(192,34-192,68); use=PulseCore.MemoryAlt.fst(117,4-117,17)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(192,34-192,68); use=PulseCore.MemoryAlt.fst(117,4-117,17)
       (FStar.PCM.frame_compatible (U_succ (U_succ (U_succ @u2))) @x3 @x4 @x6 @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_92f22eda2a1307e7153057b941c4947b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_92f22eda2a1307e7153057b941c4947b))
  :named refinement_interpretation_Tm_refine_92f22eda2a1307e7153057b941c4947b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fst(117,4-117,17)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(193,25-193,41); use=PulseCore.MemoryAlt.fst(117,4-117,17)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        @x1))
      ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fst(117,4-117,17)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(193,45-193,55); use=PulseCore.MemoryAlt.fst(117,4-117,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ @u2)))) @x3)
         @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named refinement_interpretation_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(190,22-190,43); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_3c587af58bc3d9d266ec721b3244b9b5 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
  :named refinement_kinding_Tm_refine_3c587af58bc3d9d266ec721b3244b9b5))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(191,30-192,70); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_92f22eda2a1307e7153057b941c4947b @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_92f22eda2a1307e7153057b941c4947b))
  :named refinement_kinding_Tm_refine_92f22eda2a1307e7153057b941c4947b))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.select_refine; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(193,20-193,57); use=PulseCore.MemoryAlt.fst(117,4-117,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
  :named refinement_kinding_Tm_refine_aa6fe55942e988f37b406fd03e8e04ee))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.core_ghost_ref; Namespace PulseCore.BaseHeapSig
(assert
 (! (HasType PulseCore.BaseHeapSig.core_ghost_ref (Tm_type U_zero))
  :named typing_PulseCore.BaseHeapSig.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.core_ghost_ref; Namespace PulseCore.Heap2
(assert
 (! (HasType PulseCore.Heap2.core_ghost_ref (Tm_type U_zero))
  :named typing_PulseCore.Heap2.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.core_ghost_ref; Namespace PulseCore.MemoryAlt
(assert
 (! (HasType PulseCore.MemoryAlt.core_ghost_ref (Tm_type U_zero))
  :named typing_PulseCore.MemoryAlt.core_ghost_ref))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.ghost_ref; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(215,4-215,13); use=PulseCore.MemoryAlt.fsti(215,4-215,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ @u0)))))
      (HasType @x2 (FStar.PCM.pcm (U_succ (U_succ (U_succ @u0))) @x1)))
     (HasType (PulseCore.MemoryAlt.ghost_ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((PulseCore.MemoryAlt.ghost_ref @u0 @x1 @x2))
    :qid typing_PulseCore.MemoryAlt.ghost_ref))
  :named typing_PulseCore.MemoryAlt.ghost_ref))
(push) ;; push{1
; universe local constant
(declare-fun uu___252 () Universe)
(declare-fun label_1 () Bool)



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))
  :named @kick_partial_app_203e68d1a0314ac3cf3d886b18e57f6d))












; Encoding query formula : forall (a: Type u#(3 + uu___252))
;   (p: FStar.PCM.pcm u#(3 + uu___252) a)
;   (r: PulseCore.MemoryAlt.ghost_ref u#uu___252 #a p)
;   (x: FStar.Ghost.erased u#(3 + uu___252) a)
;   (f:
;   (v: a{FStar.PCM.compatible u#(3 + uu___252) #a p (FStar.Ghost.reveal u#(3 + uu___252) #a x) v}
;       -> Prims.GTot
;         (y:
;           a
;             { FStar.PCM.compatible u#(3 + uu___252) #a p y v /\
;               FStar.PCM.frame_compatible u#(3 + uu___252) #a p x v y })))
;   (v:
;   FStar.Ghost.erased u#(3 + uu___252)
;     (v:
;       a
;         { FStar.PCM.compatible u#(3 + uu___252) #a p (FStar.Ghost.reveal u#(3 + uu___252) #a x) v /\
;           Mkpcm?.refine u#(3 + uu___252) #a p v })).
;   (* - Could not prove post-condition *)
;   forall (any_result:
;     v:
;     a
;       { FStar.PCM.compatible u#(3 + uu___252) #a p (FStar.Ghost.reveal u#(3 + uu___252) #a x) v /\
;         Mkpcm?.refine u#(3 + uu___252) #a p v }).
;     Prims.eq2 u#(3 + uu___252)
;       #(v:
;         a
;           { FStar.PCM.compatible u#(3 + uu___252) #a p (FStar.Ghost.reveal u#(3 + uu___252) #a x) v /\
;             Mkpcm?.refine u#(3 + uu___252) #a p v })
;       (FStar.Ghost.reveal u#(3 + uu___252)
;           #(v:
;             a
;               { FStar.PCM.compatible u#(3 + uu___252)
;                   #a
;                   p
;                   (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;                   v /\ Mkpcm?.refine u#(3 + uu___252) #a p v })
;           v)
;       any_result ==>
;     FStar.PCM.compatible u#(3 + uu___252)
;       #a
;       p
;       (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;       (FStar.Ghost.reveal u#(3 + uu___252)
;           #(v:
;             a
;               { FStar.PCM.compatible u#(3 + uu___252)
;                   #a
;                   p
;                   (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;                   v /\ Mkpcm?.refine u#(3 + uu___252) #a p v })
;           v) /\
;     Mkpcm?.refine u#(3 + uu___252)
;       #a
;       p
;       (FStar.Ghost.reveal u#(3 + uu___252)
;           #(v:
;             a
;               { FStar.PCM.compatible u#(3 + uu___252)
;                   #a
;                   p
;                   (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;                   v /\ Mkpcm?.refine u#(3 + uu___252) #a p v })
;           v) ==>
;     FStar.PCM.compatible u#(3 + uu___252)
;       #a
;       p
;       (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;       (FStar.Ghost.reveal u#(3 + uu___252)
;           #(v:
;             a
;               { FStar.PCM.compatible u#(3 + uu___252)
;                   #a
;                   p
;                   (FStar.Ghost.reveal u#(3 + uu___252) #a x)
;                   v /\ Mkpcm?.refine u#(3 + uu___252) #a p v })
;           v)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.ghost_read’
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
   ;; def=PulseCore.MemoryAlt.fsti(227,0-238,35); use=PulseCore.MemoryAlt.fsti(227,0-238,35)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___252)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___252))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ghost_ref uu___252 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___252))) @x0))
       (HasType @x4 (Tm_ghost_arrow_2b8dcf2d2edae8d08f88f6db0722e1c8 uu___252 @x0 @x1 @x3))
       (HasType
        @x5
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ uu___252)))
         (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(238,14-238,34)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3))
          ;; def=PulseCore.MemoryAlt.fsti(232,8-238,10); use=PulseCore.MemoryAlt.fsti(238,30-238,33)
          (=
           (FStar.Ghost.reveal
            (U_succ (U_succ (U_succ uu___252)))
            (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3)
            @x5)
           @x6)
          ;; def=PulseCore.MemoryAlt.fsti(236,17-236,33); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
          (Valid
           ;; def=PulseCore.MemoryAlt.fsti(236,17-236,33); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ uu___252)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___252))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ uu___252)))
             (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3)
             @x5)))
          ;; def=PulseCore.MemoryAlt.fsti(236,37-236,47); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
          (Valid
           ;; def=PulseCore.MemoryAlt.fsti(236,37-236,47); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ uu___252))))
              @x0)
             @x1)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ uu___252)))
             (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3)
             @x5))))
         ;; def=PulseCore.MemoryAlt.fsti(232,12-232,28); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
         (or
          label_1
          ;; def=PulseCore.MemoryAlt.fsti(232,12-232,28); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
          (Valid
           ;; def=PulseCore.MemoryAlt.fsti(232,12-232,28); use=PulseCore.MemoryAlt.fsti(238,32-238,33)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ uu___252)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___252))) @x0 @x3)
            (FStar.Ghost.reveal
             (U_succ (U_succ (U_succ uu___252)))
             (Tm_refine_aa6fe55942e988f37b406fd03e8e04ee uu___252 @x0 @x1 @x3)
             @x5)))))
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

; QUERY ID: (PulseCore.MemoryAlt.ghost_read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 (Universe Term Term Term) Term)
; haseq for Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8
;;; Fact-ids: Name PulseCore.MemoryAlt.split_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fst(114,4-114,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ @u0)))
       (FStar.Ghost.erased (U_succ (U_succ (U_succ @u0))) @x1))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ @u0)))
        (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named haseqTm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.MemoryAlt.split_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fst(114,4-114,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ (U_succ (U_succ @u2))) @x3))
      ;; def=PulseCore.MemoryAlt.fsti(166,27-166,47); use=PulseCore.MemoryAlt.fst(114,4-114,16)
      (Valid
       ;; def=PulseCore.MemoryAlt.fsti(166,27-166,47); use=PulseCore.MemoryAlt.fst(114,4-114,16)
       (FStar.PCM.composable
        (U_succ (U_succ (U_succ @u2)))
        @x3
        @x4
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x5)
        (FStar.Ghost.reveal (U_succ (U_succ (U_succ @u2))) @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named refinement_interpretation_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
; refinement kinding
;;; Fact-ids: Name PulseCore.MemoryAlt.split_action; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(166,2-166,49); use=PulseCore.MemoryAlt.fst(114,4-114,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_succ (U_succ @u0)))))
    :pattern
     ((HasType
       (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_succ (U_succ @u0))))))
    :qid refinement_kinding_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
  :named refinement_kinding_Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8))
(push) ;; push{1
; universe local constant
(declare-fun uu___166 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type u#(3 + uu___166))
;   (pcm: FStar.PCM.pcm u#(3 + uu___166) a)
;   (r: PulseCore.MemoryAlt.ghost_ref u#uu___166 #a pcm)
;   (v0: FStar.Ghost.erased u#(3 + uu___166) a)
;   (v1:
;   FStar.Ghost.erased u#(3 + uu___166) a
;     { FStar.PCM.composable u#(3 + uu___166)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v1) })
;   (any_result: a).
;   Prims.eq2 u#(3 + uu___166) #a (FStar.Ghost.reveal u#(3 + uu___166) #a v0) any_result ==>
;   (forall (any_result: a).
;       Prims.eq2 u#(3 + uu___166) #a (FStar.Ghost.reveal u#(3 + uu___166) #a v1) any_result ==>
;       FStar.PCM.composable u#(3 + uu___166)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___166) #a v1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.ghost_share’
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
   ;; def=PulseCore.MemoryAlt.fsti(250,0-258,57); use=PulseCore.MemoryAlt.fsti(250,0-258,57)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___166)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___166))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ghost_ref uu___166 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___166))) @x0))
       (HasType @x4 (Tm_refine_03b5124bff4f1fc358e04b53f39b8cc8 uu___166 @x0 @x1 @x3))
       (HasType @x5 @x0)
       ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.MemoryAlt.fsti(251,8-258,57)
       (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x3) @x5))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(251,8-258,57)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.MemoryAlt.fsti(257,25-257,35)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x4) @x6))
         ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(257,33-257,35)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(257,33-257,35)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(257,33-257,35)
           (FStar.PCM.composable
            (U_succ (U_succ (U_succ uu___166)))
            @x0
            @x1
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x3)
            (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___166))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.MemoryAlt.ghost_share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___162 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type u#(3 + uu___162))
;   (pcm: FStar.PCM.pcm u#(3 + uu___162) a)
;   (r: PulseCore.MemoryAlt.ghost_ref u#uu___162 #a pcm)
;   (v0: FStar.Ghost.erased u#(3 + uu___162) a)
;   (v1: FStar.Ghost.erased u#(3 + uu___162) a)
;   (_:
;   Prims.squash (FStar.PCM.composable u#(3 + uu___162)
;         #a
;         pcm
;         (FStar.Ghost.reveal u#(3 + uu___162) #a v0)
;         (FStar.Ghost.reveal u#(3 + uu___162) #a v1))).
;   (* - Could not prove post-condition *)
;   forall (any_result: a).
;     Prims.eq2 u#(3 + uu___162) #a (FStar.Ghost.reveal u#(3 + uu___162) #a v0) any_result ==>
;     (forall (any_result: a).
;         Prims.eq2 u#(3 + uu___162) #a (FStar.Ghost.reveal u#(3 + uu___162) #a v1) any_result ==>
;         FStar.PCM.composable u#(3 + uu___162)
;           #a
;           pcm
;           (FStar.Ghost.reveal u#(3 + uu___162) #a v0)
;           (FStar.Ghost.reveal u#(3 + uu___162) #a v1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.MemoryAlt.ghost_gather’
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
   ;; def=PulseCore.MemoryAlt.fsti(260,0-269,44); use=PulseCore.MemoryAlt.fsti(260,0-269,44)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ uu___162)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType @x2 (PulseCore.MemoryAlt.ghost_ref uu___162 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType @x4 (FStar.Ghost.erased (U_succ (U_succ (U_succ uu___162))) @x0))
       (HasType
        @x5
        (Prims.squash
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ uu___162)))
          @x0
          @x1
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3)
          (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4)))))
      ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(269,14-269,43)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 @x0)
          ;; def=FStar.PCM.fst(85,33-85,34); use=PulseCore.MemoryAlt.fsti(269,14-269,43)
          (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3) @x6))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.MemoryAlt.fsti(269,14-269,43)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 @x0)
             ;; def=FStar.PCM.fst(85,38-85,61); use=PulseCore.MemoryAlt.fsti(269,30-269,42)
             (= (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4) @x7))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(269,40-269,42)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(269,40-269,42)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.MemoryAlt.fsti(269,40-269,42)
              (FStar.PCM.composable
               (U_succ (U_succ (U_succ uu___162)))
               @x0
               @x1
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x3)
               (FStar.Ghost.reveal (U_succ (U_succ (U_succ uu___162))) @x0 @x4)))))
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

; QUERY ID: (PulseCore.MemoryAlt.ghost_gather, 1)
; STATUS: unsat
