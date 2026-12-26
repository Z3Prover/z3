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
(declare-fun Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.BaseHeapSig.emp (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.slprop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.star (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.emp (Universe) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.emp (Universe) Term)
(declare-fun PulseCore.MemoryAlt.equiv (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.slprop (Universe) Term)
(declare-fun PulseCore.MemoryAlt.star (Universe Term Term) Term)
(declare-fun PulseCore.MemoryAlt.star@tok (Universe) Term)
(declare-fun PulseCore.Semantics.__proj__Mkstate__item__pred (Universe Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.action (Universe Universe Term Term) Term)
(declare-fun PulseCore.Semantics.associative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.commutative (Universe Term Term) Term)
(declare-fun PulseCore.Semantics.is_unit (Universe Term Term Term) Term)
(declare-fun PulseCore.Semantics.post (Universe Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Semantics.state (Universe) Term)
(declare-fun Tm_abs_05431aabec0e0df0542bb859ffa7b48e (Term Universe Term Term) Term)
(declare-fun Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 (Term Universe Term) Term)
(declare-fun Tm_abs_3aa8170202737e077365ca2786b84e2b (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_51d6c4fee5631aa69706cd69108fea55 (Term Universe Term Term) Term)
(declare-fun Tm_abs_6f638d66e8e936f7df8061da26416397 (Term Universe Term) Term)
(declare-fun Tm_abs_707120434cfb363106752296fc3ff3b9 (Term Universe Term Term) Term)
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; p1: slprop -> p2: slprop -> slprop
(declare-fun Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun
 Tm_refine_0d9045a140507851cf3260e4f727453c
 (Universe Universe Universe Term Term Term Term)
 Term)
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
; interpretation_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,17-81,41); use=PulseCore.MemoryAlt.fsti(81,17-81,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd @u1))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(81,17-81,41); use=PulseCore.MemoryAlt.fsti(81,17-81,41)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (PulseCore.MemoryAlt.slprop @u1))
          (HasType @x3 (PulseCore.MemoryAlt.slprop @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (PulseCore.MemoryAlt.slprop @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd.1))
      (IsTotFun @x0)
      ;; def=PulseCore.MemoryAlt.fsti(81,17-81,41); use=PulseCore.MemoryAlt.fsti(81,17-81,41)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.MemoryAlt.slprop @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd @u1)))
    :qid PulseCore.MemoryAlt_interpretation_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd))
  :named PulseCore.MemoryAlt_interpretation_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named PulseCore.Semantics_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; Equation for PulseCore.Semantics.associative
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Semantics.associative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2)))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Semantics.associative))
  :named defn_equation_PulseCore.Semantics.associative))
; Equation for PulseCore.Semantics.commutative
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Semantics.commutative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Semantics.commutative))
  :named defn_equation_PulseCore.Semantics.commutative))
; Equation for PulseCore.Semantics.is_unit
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x3 @x2)))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.Semantics.is_unit))
  :named defn_equation_PulseCore.Semantics.is_unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for PulseCore.BaseHeapSig.emp
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.emp @u0) (PulseCore.Heap2.emp @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid equation_PulseCore.BaseHeapSig.emp))
  :named equation_PulseCore.BaseHeapSig.emp))
; Equation for PulseCore.BaseHeapSig.slprop
;;; Fact-ids: Name PulseCore.BaseHeapSig.slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(34,4-34,10); use=PulseCore.BaseHeapSig.fsti(34,4-34,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.slprop @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.slprop @u0))
    :qid equation_PulseCore.BaseHeapSig.slprop))
  :named equation_PulseCore.BaseHeapSig.slprop))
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
; Equation for PulseCore.Semantics.associative
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Semantics.associative @u0 @x1 @x2))
     ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=PulseCore.Semantics.fst(34,16-34,42); use=PulseCore.Semantics.fst(34,16-34,42)
        (=
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)))
       :qid equation_PulseCore.Semantics.associative.1)))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid equation_PulseCore.Semantics.associative))
  :named equation_PulseCore.Semantics.associative))
; Equation for PulseCore.Semantics.commutative
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Semantics.commutative @u0 @x1 @x2))
     ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=PulseCore.Semantics.fst(37,14-37,28); use=PulseCore.Semantics.fst(37,14-37,28)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid equation_PulseCore.Semantics.commutative.1)))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid equation_PulseCore.Semantics.commutative))
  :named equation_PulseCore.Semantics.commutative))
; Equation for PulseCore.Semantics.is_unit
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
     ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.Semantics.fst(40,12-40,36); use=PulseCore.Semantics.fst(40,12-40,36)
        (and
         ;; def=PulseCore.Semantics.fst(40,12-40,22); use=PulseCore.Semantics.fst(40,12-40,22)
         (= (ApplyTT (ApplyTT @x3 @x2) @x4) @x4)
         ;; def=PulseCore.Semantics.fst(40,26-40,36); use=PulseCore.Semantics.fst(40,26-40,36)
         (= (ApplyTT (ApplyTT @x3 @x4) @x2) @x4)))
       :qid equation_PulseCore.Semantics.is_unit.1)))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Semantics.is_unit))
  :named equation_PulseCore.Semantics.is_unit))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.emp))
  :named function_token_typing_PulseCore.BaseHeapSig.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.emp; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(191,4-191,7); use=PulseCore.Heap2.fsti(191,4-191,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.emp @u0) (PulseCore.Heap2.slprop @u0))
    :pattern ((PulseCore.Heap2.emp @u0))
    :qid function_token_typing_PulseCore.Heap2.emp))
  :named function_token_typing_PulseCore.Heap2.emp))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.emp; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(79,4-79,7); use=PulseCore.MemoryAlt.fsti(79,4-79,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.emp @u0) (PulseCore.MemoryAlt.slprop @u0))
    :pattern ((PulseCore.MemoryAlt.emp @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.emp))
  :named function_token_typing_PulseCore.MemoryAlt.emp))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(38,4-38,10); use=PulseCore.MemoryAlt.fsti(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.slprop @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.slprop @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.slprop))
  :named function_token_typing_PulseCore.MemoryAlt.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.star@tok @u0) (Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd @u0))
    :pattern ((PulseCore.MemoryAlt.star@tok @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.star))
  :named function_token_typing_PulseCore.MemoryAlt.star))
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
; interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,11-34,42); use=PulseCore.Semantics.fst(34,11-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
  :named interpretation_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
; interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x1
      (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x0)))
    :pattern ((ApplyTT (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b))
  :named interpretation_Tm_abs_3aa8170202737e077365ca2786b84e2b))
; interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_3aa8170202737e077365ca2786b84e2b @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
  :named interpretation_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
; interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
; interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) @x0)
      (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x0) @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9))
  :named interpretation_Tm_abs_707120434cfb363106752296fc3ff3b9))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,17-33,18); use=PulseCore.Semantics.fst(33,23-33,34)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,17-81,41); use=PulseCore.MemoryAlt.fsti(81,17-81,41)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern
     ((HasType
       (Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ @u0)))))))
    :qid kinding_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd))
  :named kinding_Tm_arrow_eac1c71fe9cb4d6f60cc7ec41a2056bd))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2)))
     ;; def=PulseCore.Semantics.fst(34,2-34,42); use=PulseCore.Semantics.fst(34,2-34,42)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=PulseCore.Semantics.fst(34,16-34,42); use=PulseCore.Semantics.fst(34,16-34,42)
        (=
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)))
       :qid l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x1 @u0 @x2))))
    :qid l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac))
  :named l_quant_interp_239fac86083b2c62b9fbec9f9dee8fac))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=PulseCore.Semantics.fst(40,12-40,36); use=PulseCore.Semantics.fst(40,12-40,36)
        (and
         ;; def=PulseCore.Semantics.fst(40,12-40,22); use=PulseCore.Semantics.fst(40,12-40,22)
         (= (ApplyTT (ApplyTT @x2 @x3) @x4) @x4)
         ;; def=PulseCore.Semantics.fst(40,26-40,36); use=PulseCore.Semantics.fst(40,26-40,36)
         (= (ApplyTT (ApplyTT @x2 @x4) @x3) @x4)))
       :qid l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_707120434cfb363106752296fc3ff3b9 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd))
  :named l_quant_interp_e8d56ab26cb101250b0ad1ecd25de3bd))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
     ;; def=PulseCore.Semantics.fst(37,2-37,28); use=PulseCore.Semantics.fst(37,2-37,28)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=PulseCore.Semantics.fst(37,14-37,28); use=PulseCore.Semantics.fst(37,14-37,28)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2))))
    :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
  :named l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
; Lemma: PulseCore.MemoryAlt.slprop_equiv_refl
;;; Fact-ids: Name PulseCore.MemoryAlt.slprop_equiv_refl; Namespace PulseCore.MemoryAlt
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.MemoryAlt.slprop @u0))
     ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fsti(56,10-56,23)
     (Valid
      ;; def=PulseCore.MemoryAlt.fsti(56,10-56,23); use=PulseCore.MemoryAlt.fsti(56,10-56,23)
      (PulseCore.MemoryAlt.equiv @u0 @x1 @x1)))
    :pattern ((PulseCore.MemoryAlt.equiv @u0 @x1 @x1))
    :qid lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
  :named lemma_PulseCore.MemoryAlt.slprop_equiv_refl))
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.Semantics.m; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Ret; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Act; Namespace PulseCore.Semantics; Name PulseCore.Semantics.Par; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(136,7-138,40); use=PulseCore.Semantics.fst(138,11-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (PulseCore.Semantics.state @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (PulseCore.Semantics.action @u1 @u0 @x4 @x3))
        (HasType @x7 (PulseCore.Semantics.post @u1 @u2 @x4 @x5)))
       (HasType
        (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
  :named non_total_function_typing_Non_total_Tm_arrow_05711733c0e43976df18159280e0d41a))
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
;;; Fact-ids: Name PulseCore.Semantics.__proj__Act__item__k; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.Semantics.fst(133,4-138,40); use=PulseCore.Semantics.fst(133,4-138,40)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (PulseCore.Semantics.state @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (PulseCore.Semantics.__proj__Mkstate__item__pred @u0 @x3))
        (HasType @x6 (PulseCore.Semantics.post @u0 @u1 @x3 @x4))
        (HasType @x7 (Tm_refine_0d9045a140507851cf3260e4f727453c @u0 @u1 @u2 @x3 @x4 @x5 @x6)))
       (HasType
        (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
  :named non_total_function_typing_Non_total_Tm_arrow_35307e3181c6aec9900a4df266436813))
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
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.bind; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,48)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x3 @u1 @x4 @u0))
        (HasType @x7 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x3 @u1 @u2 @x4 @x5 @u0)))
       (HasType
        (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
  :named non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.MemoryAlt.star; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.MemoryAlt.fsti(81,4-81,8); use=PulseCore.MemoryAlt.fsti(81,4-81,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.MemoryAlt.star@tok @u0) @x1) @x2)
       (PulseCore.MemoryAlt.star @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.MemoryAlt.star@tok @u0) @x1) @x2))
      :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.MemoryAlt.star.1))
    :pattern ((PulseCore.MemoryAlt.star@tok @u0))
    :qid token_correspondence_PulseCore.MemoryAlt.star))
  :named token_correspondence_PulseCore.MemoryAlt.star))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.emp @u0) (PulseCore.BaseHeapSig.slprop @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid typing_PulseCore.BaseHeapSig.emp))
  :named typing_PulseCore.BaseHeapSig.emp))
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
;;; Fact-ids: Name PulseCore.Heap2.slprop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(146,4-146,10); use=PulseCore.Heap2.fsti(146,4-146,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.slprop @u0))
    :qid typing_PulseCore.Heap2.slprop))
  :named typing_PulseCore.Heap2.slprop))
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
;;; Fact-ids: Name PulseCore.MemoryAlt.equiv; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(44,4-44,9); use=PulseCore.MemoryAlt.fsti(44,4-44,9)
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
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(33,4-33,15); use=PulseCore.Semantics.fst(33,4-33,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.associative @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Semantics.associative @u0 @x1 @x2))
    :qid typing_PulseCore.Semantics.associative))
  :named typing_PulseCore.Semantics.associative))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(36,4-36,15); use=PulseCore.Semantics.fst(36,4-36,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.commutative @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Semantics.commutative @u0 @x1 @x2))
    :qid typing_PulseCore.Semantics.commutative))
  :named typing_PulseCore.Semantics.commutative))
; free var typing
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(39,4-39,11); use=PulseCore.Semantics.fst(39,4-39,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Semantics.is_unit @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Semantics.is_unit))
  :named typing_PulseCore.Semantics.is_unit))
; typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,11-34,42); use=PulseCore.Semantics.fst(34,11-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_0c217f669106bbbe3da7649e2d9cdf51 @x0 @u1 @x2))
    :qid typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
  :named typing_Tm_abs_0c217f669106bbbe3da7649e2d9cdf51))
; typing_Tm_abs_3aa8170202737e077365ca2786b84e2b
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_3aa8170202737e077365ca2786b84e2b @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_3aa8170202737e077365ca2786b84e2b @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_3aa8170202737e077365ca2786b84e2b))
  :named typing_Tm_abs_3aa8170202737e077365ca2786b84e2b))
; typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55
;;; Fact-ids: Name PulseCore.Semantics.associative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(34,13-34,42); use=PulseCore.Semantics.fst(34,13-34,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_51d6c4fee5631aa69706cd69108fea55 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
  :named typing_Tm_abs_51d6c4fee5631aa69706cd69108fea55))
; typing_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name PulseCore.Semantics.commutative; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(37,11-37,28); use=PulseCore.Semantics.fst(37,11-37,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2))
    :qid typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
; typing_Tm_abs_707120434cfb363106752296fc3ff3b9
;;; Fact-ids: Name PulseCore.Semantics.is_unit; Namespace PulseCore.Semantics
(assert
 (! ;; def=PulseCore.Semantics.fst(40,2-40,36); use=PulseCore.Semantics.fst(40,2-40,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_707120434cfb363106752296fc3ff3b9 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_707120434cfb363106752296fc3ff3b9 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_707120434cfb363106752296fc3ff3b9))
  :named typing_Tm_abs_707120434cfb363106752296fc3ff3b9))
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
(declare-fun a () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
  :named refinement_kinding_Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.MemoryAlt.slprop @u2))
          ;; def=PulseCore.IndirectionTheoryActions.fst(28,24-28,40); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
          (Valid
           ;; def=PulseCore.IndirectionTheoryActions.fst(28,24-28,40); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
           (PulseCore.MemoryAlt.equiv @u2 @x3 @x4)))
         ;; def=PulseCore.IndirectionTheoryActions.fst(28,45-28,51); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
         (= @x3 @x4))
        :qid refinement_interpretation_Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
  :named refinement_interpretation_Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
; haseq for Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u0 @x1))))
    :qid haseqTm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
  :named haseqTm_refine_62043cb9bf5b2c145cc684bb2806d3ab))
; x: PM.slprop -> squash (forall (q: PM.slprop). PM.equiv x q ==> x == q)
(declare-fun Tm_arrow_a854ffadd17c7739d0716f7a59cec221 (Universe) Term)
; kinding_Tm_arrow_a854ffadd17c7739d0716f7a59cec221
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(44,17-44,27); use=PulseCore.MemoryAlt.fsti(44,17-44,27)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern
     ((HasType
       (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ @u0)))))))
    :qid kinding_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
  :named kinding_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(44,17-44,27); use=PulseCore.MemoryAlt.fsti(44,17-44,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u2)))
    :qid PulseCore.IndirectionTheoryActions_pre_typing_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
  :named PulseCore.IndirectionTheoryActions_pre_typing_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
; interpretation_Tm_arrow_a854ffadd17c7739d0716f7a59cec221
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(44,17-44,27); use=PulseCore.MemoryAlt.fsti(44,17-44,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u1))
     (and
      ;; def=PulseCore.MemoryAlt.fsti(44,17-44,27); use=PulseCore.MemoryAlt.fsti(44,17-44,27)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.MemoryAlt.slprop @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_62043cb9bf5b2c145cc684bb2806d3ab @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         PulseCore.IndirectionTheoryActions_interpretation_Tm_arrow_a854ffadd17c7739d0716f7a59cec221.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 @u1)))
    :qid PulseCore.IndirectionTheoryActions_interpretation_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
  :named PulseCore.IndirectionTheoryActions_interpretation_Tm_arrow_a854ffadd17c7739d0716f7a59cec221))
(declare-fun Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65))
  :named refinement_kinding_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.MemoryAlt.slprop @u2))
         ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (PulseCore.MemoryAlt.slprop @u2))
             ;; def=PulseCore.IndirectionTheoryActions.fst(28,24-28,40); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
             (Valid
              ;; def=PulseCore.IndirectionTheoryActions.fst(28,24-28,40); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
              (PulseCore.MemoryAlt.equiv @u2 @x3 @x4)))
            ;; def=PulseCore.IndirectionTheoryActions.fst(28,45-28,51); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
            (= @x3 @x4))
           :qid refinement_interpretation_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65.2)))
        :qid refinement_interpretation_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u2)))
    :qid refinement_interpretation_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65))
  :named refinement_interpretation_Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65))
; haseq for Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 @u0))))
    :qid haseqTm_refine_e7a2f8e1a9a2a8a175f172f936545f65))
  :named haseqTm_refine_e7a2f8e1a9a2a8a175f172f936545f65))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.MemoryAlt.star @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.MemoryAlt.star@tok @u0) @x1) @x2))
    :pattern ((PulseCore.MemoryAlt.star @u0 @x1 @x2))
    :qid @kick_partial_app_b95349f7d02ec5aa4b2466650125742a))
  :named @kick_partial_app_b95349f7d02ec5aa4b2466650125742a))


; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   (forall (p: PulseCore.MemoryAlt.slprop).
;       (* - Could not prove post-condition *)
;       forall (q: PulseCore.MemoryAlt.slprop).
;         (* - Could not prove post-condition *)
;         forall (_: Prims.squash (PulseCore.MemoryAlt.equiv p q)).
;           (* - Could not prove post-condition *) PulseCore.MemoryAlt.equiv p q) /\
;   (forall (any_result:
;       (x: PulseCore.MemoryAlt.slprop
;           -> Prims.squash (forall (q: PulseCore.MemoryAlt.slprop).
;                   PulseCore.MemoryAlt.equiv x q ==> x == q)))
;       (any_result:
;       Prims.squash (forall (x: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;             PulseCore.MemoryAlt.equiv x q ==> x == q))
;       (any_result:
;       Prims.squash (forall (x: PulseCore.MemoryAlt.slprop) (q: PulseCore.MemoryAlt.slprop).
;             PulseCore.MemoryAlt.equiv x q ==> x == q))
;       (pure_result: Prims.unit).
;       (forall (x: PulseCore.MemoryAlt.slprop) (y: PulseCore.MemoryAlt.slprop).
;           PulseCore.MemoryAlt.equiv (PulseCore.MemoryAlt.star x y) (PulseCore.MemoryAlt.star y x)) ==>
;       (forall (pure_result: Prims.unit).
;           (forall (x: PulseCore.MemoryAlt.slprop)
;               (y: PulseCore.MemoryAlt.slprop)
;               (z: PulseCore.MemoryAlt.slprop).
;               PulseCore.MemoryAlt.equiv (PulseCore.MemoryAlt.star x (PulseCore.MemoryAlt.star y z))
;                 (PulseCore.MemoryAlt.star (PulseCore.MemoryAlt.star x y) z)) ==>
;           (forall (pure_result: Prims.unit).
;               (forall (x: PulseCore.MemoryAlt.slprop).
;                   PulseCore.MemoryAlt.equiv x (PulseCore.MemoryAlt.star x PulseCore.MemoryAlt.emp)) ==>
;               PulseCore.Semantics.associative PulseCore.MemoryAlt.star /\
;               PulseCore.Semantics.commutative PulseCore.MemoryAlt.star /\
;               PulseCore.Semantics.is_unit PulseCore.MemoryAlt.emp PulseCore.MemoryAlt.star)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pm_sep_laws’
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
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
      (and
       ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-38,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (PulseCore.MemoryAlt.slprop a))
          ;; def=PulseCore.IndirectionTheoryActions.fst(28,2-32,3); use=PulseCore.IndirectionTheoryActions.fst(28,2-32,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (PulseCore.MemoryAlt.slprop a))
             ;; def=PulseCore.IndirectionTheoryActions.fst(29,7-32,3); use=PulseCore.IndirectionTheoryActions.fst(29,7-32,3)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Prims.squash (PulseCore.MemoryAlt.equiv a @x1 @x2)))
                ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.IndirectionTheoryActions.fst(31,7-31,28)
                (or
                 label_1
                 ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.IndirectionTheoryActions.fst(31,7-31,28)
                 (Valid
                  ;; def=PulseCore.MemoryAlt.fsti(52,14-52,25); use=PulseCore.IndirectionTheoryActions.fst(31,7-31,28)
                  (PulseCore.MemoryAlt.equiv a @x1 @x2))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Tm_arrow_a854ffadd17c7739d0716f7a59cec221 a))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 a))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(28,2-38,3)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_refine_e7a2f8e1a9a2a8a175f172f936545f65 a))
                ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(35,4-35,18)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=FStar.Classical.fsti(233,12-233,43); use=PulseCore.IndirectionTheoryActions.fst(35,4-35,18)
                    (forall ((@x5 Term) (@x6 Term))
                     (! (implies
                       (and
                        (HasType @x5 (PulseCore.MemoryAlt.slprop a))
                        (HasType @x6 (PulseCore.MemoryAlt.slprop a)))
                       ;; def=PulseCore.MemoryAlt.fsti(100,10-100,49); use=PulseCore.IndirectionTheoryActions.fst(35,4-35,18)
                       (Valid
                        ;; def=PulseCore.MemoryAlt.fsti(100,10-100,49); use=PulseCore.IndirectionTheoryActions.fst(35,4-35,18)
                        (PulseCore.MemoryAlt.equiv
                         a
                         (PulseCore.MemoryAlt.star a @x5 @x6)
                         (PulseCore.MemoryAlt.star a @x6 @x5))))
                      :qid @query.8)))
                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(36,4-36,18)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       ;; def=FStar.Classical.fsti(252,12-252,56); use=PulseCore.IndirectionTheoryActions.fst(36,4-36,18)
                       (forall ((@x6 Term) (@x7 Term) (@x8 Term))
                        (! (implies
                          (and
                           (HasType @x6 (PulseCore.MemoryAlt.slprop a))
                           (HasType @x7 (PulseCore.MemoryAlt.slprop a))
                           (HasType @x8 (PulseCore.MemoryAlt.slprop a)))
                          ;; def=PulseCore.MemoryAlt.fsti(103,10-105,38); use=PulseCore.IndirectionTheoryActions.fst(36,4-36,18)
                          (Valid
                           ;; def=PulseCore.MemoryAlt.fsti(103,10-105,38); use=PulseCore.IndirectionTheoryActions.fst(36,4-36,18)
                           (PulseCore.MemoryAlt.equiv
                            a
                            (PulseCore.MemoryAlt.star a @x6 (PulseCore.MemoryAlt.star a @x7 @x8))
                            (PulseCore.MemoryAlt.star a (PulseCore.MemoryAlt.star a @x6 @x7) @x8))))
                         :qid @query.10)))
                      ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,16)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.unit)
                          ;; def=FStar.Classical.fsti(197,12-197,32); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,16)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 (PulseCore.MemoryAlt.slprop a))
                             ;; def=PulseCore.MemoryAlt.fsti(86,10-86,36); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,16)
                             (Valid
                              ;; def=PulseCore.MemoryAlt.fsti(86,10-86,36); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,16)
                              (PulseCore.MemoryAlt.equiv
                               a
                               @x7
                               (PulseCore.MemoryAlt.star a @x7 (PulseCore.MemoryAlt.emp a)))))
                            :qid @query.12)))
                         ;; def=PulseCore.IndirectionTheoryActions.fst(23,4-25,32); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                         (and
                          ;; def=PulseCore.IndirectionTheoryActions.fst(23,4-23,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                          (or
                           label_2
                           ;; def=PulseCore.IndirectionTheoryActions.fst(23,4-23,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                           (Valid
                            ;; def=PulseCore.IndirectionTheoryActions.fst(23,4-23,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                            (PulseCore.Semantics.associative
                             (U_succ (U_succ (U_succ (U_succ a))))
                             (PulseCore.MemoryAlt.slprop a)
                             (PulseCore.MemoryAlt.star@tok a))))
                          ;; def=PulseCore.IndirectionTheoryActions.fst(24,4-24,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                          (or
                           label_3
                           ;; def=PulseCore.IndirectionTheoryActions.fst(24,4-24,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                           (Valid
                            ;; def=PulseCore.IndirectionTheoryActions.fst(24,4-24,29); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                            (PulseCore.Semantics.commutative
                             (U_succ (U_succ (U_succ (U_succ a))))
                             (PulseCore.MemoryAlt.slprop a)
                             (PulseCore.MemoryAlt.star@tok a))))
                          ;; def=PulseCore.IndirectionTheoryActions.fst(25,4-25,32); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                          (or
                           label_4
                           ;; def=PulseCore.IndirectionTheoryActions.fst(25,4-25,32); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                           (Valid
                            ;; def=PulseCore.IndirectionTheoryActions.fst(25,4-25,32); use=PulseCore.IndirectionTheoryActions.fst(37,4-37,31)
                            (PulseCore.Semantics.is_unit
                             (U_succ (U_succ (U_succ (U_succ a))))
                             (PulseCore.MemoryAlt.slprop a)
                             (PulseCore.MemoryAlt.emp a)
                             (PulseCore.MemoryAlt.star@tok a))))))
                        :qid @query.11)))
                     :qid @query.9)))
                  :qid @query.7)))
               :qid @query.6)))
            :qid @query.5)))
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

; QUERY ID: (PulseCore.IndirectionTheoryActions.pm_sep_laws, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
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
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.affine_prop (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.current_loc (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.disjoint (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.emp (Dummy_sort) Term)
(declare-fun PulseCore.IndirectionTheorySep.interp (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.interp@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.join (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.level (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.slprop () Term)
(declare-fun PulseCore.IndirectionTheorySep.split_mem (Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.star@tok () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem () Term)
(declare-fun PulseCore.IndirectionTheorySep.timeless_mem_of (Term) Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
(declare-fun Tm_abs_403f7ffa43db7afe882f75e016abc4cd (Term) Term)
(declare-fun Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c (Term Term) Term)
; p: slprop -> q: (_: mem -> Prims.prop){affine_prop q}
(declare-fun Tm_arrow_34cb5875502fd2b42a35436e470846cd () Term)
; p: slprop -> q: slprop -> slprop
(declare-fun Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1 () Term)
; m: mem -> Prims.prop
(declare-fun Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca () Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_326a11dd426d787fde91e51440f7e0c6 (Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_76f79c571fd1c6934619552678badbcf () Term)
(declare-fun Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b (Term Term) Term)
(declare-fun Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 (Term) Term)
(declare-fun Tm_refine_bf59097bad3926d435ba6fbc6b23dd50 () Term)
(declare-fun Tm_refine_bfee3778b686fcf14598957384df16da (Term Term) Term)
(declare-fun Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 (Term Term) Term)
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
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.interp@tok))
  :named @kick_partial_app_27e083c839d0e0ee5fb74d6751e1da14))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.IndirectionTheorySep.star@tok))
  :named @kick_partial_app_84c4af0df15e876c9ac5c75e0cdd3305))
; interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,14-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,14-99,58)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_34cb5875502fd2b42a35436e470846cd)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(99,14-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,14-99,58)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
         (HasType (ApplyTT @x0 @x1) Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_34cb5875502fd2b42a35436e470846cd))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
; interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
          (HasType @x2 PulseCore.IndirectionTheorySep.slprop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) PulseCore.IndirectionTheorySep.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheorySep.fsti(60,14-60,30); use=PulseCore.IndirectionTheorySep.fsti(60,14-60,30)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.IndirectionTheorySep.slprop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(53,15-54,6); use=PulseCore.IndirectionTheorySep.fsti(53,15-54,6)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
     (and
      ;; def=PulseCore.IndirectionTheorySep.fsti(53,15-54,6); use=PulseCore.IndirectionTheorySep.fsti(53,15-54,6)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
    :qid PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
  :named PulseCore.IndirectionTheorySep_interpretation_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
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
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
; Equation for PulseCore.IndirectionTheorySep.affine_prop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.affine_prop @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.mem
      (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid defn_equation_PulseCore.IndirectionTheorySep.affine_prop))
  :named defn_equation_PulseCore.IndirectionTheorySep.affine_prop))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for PulseCore.BaseHeapSig.disjoint_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.disjoint_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(13,4-13,16); use=PulseCore.BaseHeapSig.fsti(13,4-13,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2) (PulseCore.Heap2.disjoint @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.disjoint_mem))
  :named equation_PulseCore.BaseHeapSig.disjoint_mem))
; Equation for PulseCore.BaseHeapSig.join_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.join_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,4-15,12); use=PulseCore.BaseHeapSig.fsti(15,4-15,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2) (PulseCore.Heap2.join @u0 @x1 @x2))
    :pattern ((PulseCore.BaseHeapSig.join_mem @u0 @x1 @x2))
    :qid equation_PulseCore.BaseHeapSig.join_mem))
  :named equation_PulseCore.BaseHeapSig.join_mem))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; Equation for PulseCore.IndirectionTheorySep.affine_prop
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (=
     (Valid (PulseCore.IndirectionTheorySep.affine_prop @x0))
     ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType @x2 PulseCore.IndirectionTheorySep.mem)
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
          (ApplyTT @x0 @x1))
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
          (PulseCore.IndirectionTheorySep.disjoint @x1 @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.join @x1 @x2))))
       :qid equation_PulseCore.IndirectionTheorySep.affine_prop.1)))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid equation_PulseCore.IndirectionTheorySep.affine_prop))
  :named equation_PulseCore.IndirectionTheorySep.affine_prop))
; Equation for PulseCore.IndirectionTheorySep.timeless_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (= PulseCore.IndirectionTheorySep.timeless_mem (PulseCore.MemoryAlt.mem U_zero))
  :named equation_PulseCore.IndirectionTheorySep.timeless_mem))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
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
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.interp@tok Tm_arrow_34cb5875502fd2b42a35436e470846cd))
     ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x1)
        (PulseCore.IndirectionTheorySep.interp @x1))
       :pattern ((PulseCore.IndirectionTheorySep.interp @x1))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.interp.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.interp@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.interp))
  :named function_token_typing_PulseCore.IndirectionTheorySep.interp))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.mem))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.slprop))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.IndirectionTheorySep.star@tok Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
     ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x1) @x2)
        (PulseCore.IndirectionTheorySep.star @x1 @x2))
       :pattern ((PulseCore.IndirectionTheorySep.star @x1 @x2))
       :qid function_token_typing_PulseCore.IndirectionTheorySep.star.1)))
    :pattern ((ApplyTT @x0 PulseCore.IndirectionTheorySep.star@tok))
    :qid function_token_typing_PulseCore.IndirectionTheorySep.star))
  :named function_token_typing_PulseCore.IndirectionTheorySep.star))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.timeless_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.IndirectionTheorySep.timeless_mem))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.mem))
  :named function_token_typing_PulseCore.MemoryAlt.mem))
; haseq for Tm_refine_326a11dd426d787fde91e51440f7e0c6
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheorySep.fsti(124,2-132,1)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x0 @x1 @x2))))
    :qid haseqTm_refine_326a11dd426d787fde91e51440f7e0c6))
  :named haseqTm_refine_326a11dd426d787fde91e51440f7e0c6))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_76f79c571fd1c6934619552678badbcf
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_76f79c571fd1c6934619552678badbcf))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_76f79c571fd1c6934619552678badbcf))
; haseq for Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.prop)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1))))
    :qid haseqTm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named haseqTm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; haseq for Tm_refine_9d7f3b20e568196355a7831f26eaf1a1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0))))
    :qid haseqTm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named haseqTm_refine_9d7f3b20e568196355a7831f26eaf1a1))
; haseq for Tm_refine_bf59097bad3926d435ba6fbc6b23dd50
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)))
  :named haseqTm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; haseq for Tm_refine_bfee3778b686fcf14598957384df16da
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1))))
    :qid haseqTm_refine_bfee3778b686fcf14598957384df16da))
  :named haseqTm_refine_bfee3778b686fcf14598957384df16da))
; haseq for Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(123,36-123,76); use=PulseCore.IndirectionTheorySep.fsti(123,36-123,76)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (FStar.Ghost.erased
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x0 @x1))))
    :qid haseqTm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
  :named haseqTm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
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
; interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x1) @x0)
     (Prims.l_Forall
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.IndirectionTheorySep.mem
      (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x1) @x0))
    :qid interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
  :named interpretation_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
; interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x2) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x1 @x2) (PulseCore.IndirectionTheorySep.disjoint @x2 @x0))
      (ApplyTT @x1 (PulseCore.IndirectionTheorySep.join @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
  :named interpretation_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
; kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_34cb5875502fd2b42a35436e470846cd
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_34cb5875502fd2b42a35436e470846cd))
; kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_b39e18dac8703e78a6c88c1be6236cc1))
; kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.is_full; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.IndirectionTheorySep.mem
       (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)))
     ;; def=PulseCore.IndirectionTheorySep.fsti(97,2-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,2-97,63)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 PulseCore.IndirectionTheorySep.mem)
         (HasType @x2 PulseCore.IndirectionTheorySep.mem)
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,22-97,26); use=PulseCore.IndirectionTheorySep.fsti(97,22-97,26)
          (ApplyTT @x0 @x1))
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
         (Valid
          ;; def=PulseCore.IndirectionTheorySep.fsti(97,30-97,44); use=PulseCore.IndirectionTheorySep.fsti(97,30-97,44)
          (PulseCore.IndirectionTheorySep.disjoint @x1 @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(97,49-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,49-97,63)
         (ApplyTT @x0 (PulseCore.IndirectionTheorySep.join @x1 @x2))))
       :qid l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem
        (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0))))
    :qid l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995))
  :named l_quant_interp_ff05b162c7b4f7df1e87e8cc0f109995))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheorySep.fsti(124,2-132,1)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)))
      (let ((@lb5 @x1))
       ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-131,14); use=PulseCore.IndirectionTheorySep.fsti(126,4-131,14)
       (and
        ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheorySep.fsti(126,4-126,16)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheorySep.fsti(126,4-126,16)
         (PulseCore.IndirectionTheorySep.disjoint
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(127,4-127,24); use=PulseCore.IndirectionTheorySep.fsti(127,4-127,24)
        (=
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          @x2)
         (PulseCore.IndirectionTheorySep.join
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(128,4-128,22); use=PulseCore.IndirectionTheorySep.fsti(128,4-128,22)
        (=
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(128,26-128,44); use=PulseCore.IndirectionTheorySep.fsti(128,26-128,44)
        (=
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(129,4-129,34); use=PulseCore.IndirectionTheorySep.fsti(129,4-129,34)
        (=
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(129,38-129,68); use=PulseCore.IndirectionTheorySep.fsti(129,38-129,68)
        (=
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(130,4-130,14); use=PulseCore.IndirectionTheorySep.fsti(130,4-130,14)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(130,4-130,14); use=PulseCore.IndirectionTheorySep.fsti(130,4-130,14)
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x3)
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(131,4-131,14); use=PulseCore.IndirectionTheorySep.fsti(131,4-131,14)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(131,4-131,14); use=PulseCore.IndirectionTheorySep.fsti(131,4-131,14)
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x4)
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_326a11dd426d787fde91e51440f7e0c6))
  :named refinement_interpretation_Tm_refine_326a11dd426d787fde91e51440f7e0c6))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-71,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_76f79c571fd1c6934619552678badbcf)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-69,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-69,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(69,4-69,20); use=PulseCore.IndirectionTheorySep.fsti(69,4-69,20)
       (PulseCore.Semantics.associative
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        PulseCore.IndirectionTheorySep.star@tok))
      ;; def=PulseCore.IndirectionTheorySep.fsti(70,4-70,20); use=PulseCore.IndirectionTheorySep.fsti(70,4-70,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(70,4-70,20); use=PulseCore.IndirectionTheorySep.fsti(70,4-70,20)
       (PulseCore.Semantics.commutative
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        PulseCore.IndirectionTheorySep.star@tok))
      ;; def=PulseCore.IndirectionTheorySep.fsti(71,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(71,4-71,20)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(71,4-71,20); use=PulseCore.IndirectionTheorySep.fsti(71,4-71,20)
       (PulseCore.Semantics.is_unit
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.slprop
        (PulseCore.IndirectionTheorySep.emp Dummy_value)
        PulseCore.IndirectionTheorySep.star@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_76f79c571fd1c6934619552678badbcf))
    :qid refinement_interpretation_Tm_refine_76f79c571fd1c6934619552678badbcf))
  :named refinement_interpretation_Tm_refine_76f79c571fd1c6934619552678badbcf))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.prop)
      ;; def=PulseCore.IndirectionTheorySep.fsti(75,36-78,24); use=PulseCore.IndirectionTheorySep.fsti(75,36-78,24)
      (implies
       ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-75,28); use=PulseCore.IndirectionTheorySep.fsti(75,36-75,37)
       (Valid
        ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-75,28); use=PulseCore.IndirectionTheorySep.fsti(75,36-75,37)
        @x1)
       ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-78,24); use=PulseCore.IndirectionTheorySep.fsti(76,4-78,24)
       (and
        ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-76,60); use=PulseCore.IndirectionTheorySep.fsti(76,4-76,60)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(76,4-76,60); use=PulseCore.IndirectionTheorySep.fsti(76,4-76,60)
         (PulseCore.BaseHeapSig.disjoint_mem
          (U_succ (U_succ (U_succ U_zero)))
          (PulseCore.IndirectionTheorySep.timeless_mem_of @x2)
          (PulseCore.IndirectionTheorySep.timeless_mem_of @x3)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(77,4-77,36); use=PulseCore.IndirectionTheorySep.fsti(77,4-77,36)
        (=
         (PulseCore.IndirectionTheorySep.current_loc @x2)
         (PulseCore.IndirectionTheorySep.current_loc @x3))
        ;; def=PulseCore.IndirectionTheorySep.fsti(78,4-78,24); use=PulseCore.IndirectionTheorySep.fsti(78,4-78,24)
        (= (PulseCore.IndirectionTheorySep.level @x2) (PulseCore.IndirectionTheorySep.level @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named refinement_interpretation_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheorySep.fsti(79,28-79,42)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheorySep.fsti(79,28-79,42)
       (PulseCore.IndirectionTheorySep.disjoint @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x2)))
    :qid refinement_interpretation_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named refinement_interpretation_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,24-99,58); use=PulseCore.IndirectionTheorySep.fsti(99,24-99,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bf59097bad3926d435ba6fbc6b23dd50)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
      ;; def=PulseCore.IndirectionTheorySep.fsti(99,43-99,56); use=PulseCore.IndirectionTheorySep.fsti(99,43-99,56)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(99,43-99,56); use=PulseCore.IndirectionTheorySep.fsti(99,43-99,56)
       (PulseCore.IndirectionTheorySep.affine_prop @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
    :qid refinement_interpretation_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
  :named refinement_interpretation_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfee3778b686fcf14598957384df16da @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheorySep.fsti(80,10-80,83)
      (=
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x1)
       (PulseCore.BaseHeapSig.join_mem
        (U_succ (U_succ (U_succ U_zero)))
        (PulseCore.IndirectionTheorySep.timeless_mem_of @x2)
        (PulseCore.IndirectionTheorySep.timeless_mem_of @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfee3778b686fcf14598957384df16da @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bfee3778b686fcf14598957384df16da))
  :named refinement_interpretation_Tm_refine_bfee3778b686fcf14598957384df16da))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(123,36-123,76); use=PulseCore.IndirectionTheorySep.fsti(123,36-123,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Ghost.erased
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem))
      ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheorySep.fsti(123,52-123,73)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheorySep.fsti(123,52-123,73)
       (ApplyTT
        (ApplyTT
         PulseCore.IndirectionTheorySep.interp@tok
         (PulseCore.IndirectionTheorySep.star @x2 @x3))
        (FStar.Ghost.reveal
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
  :named refinement_interpretation_Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheorySep.fsti(124,2-132,1)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x0 @x1 @x2)
     (Tm_type
      (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x0 @x1 @x2)
       (Tm_type
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid refinement_kinding_Tm_refine_326a11dd426d787fde91e51440f7e0c6))
  :named refinement_kinding_Tm_refine_326a11dd426d787fde91e51440f7e0c6))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.sep_laws; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType Tm_refine_76f79c571fd1c6934619552678badbcf (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_76f79c571fd1c6934619552678badbcf))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,27-78,26); use=PulseCore.IndirectionTheorySep.fsti(75,27-78,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
  :named refinement_kinding_Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheorySep.fsti(79,18-79,45)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
  :named refinement_kinding_Tm_refine_9d7f3b20e568196355a7831f26eaf1a1))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   Tm_refine_bf59097bad3926d435ba6fbc6b23dd50
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheorySep.fsti(80,2-80,85)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_bfee3778b686fcf14598957384df16da))
  :named refinement_kinding_Tm_refine_bfee3778b686fcf14598957384df16da))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(123,36-123,76); use=PulseCore.IndirectionTheorySep.fsti(123,36-123,76)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
  :named refinement_kinding_Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x0)
     (PulseCore.IndirectionTheorySep.interp @x0))
    :pattern ((ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x0))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.interp))
  :named token_correspondence_PulseCore.IndirectionTheorySep.interp))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1)
     (PulseCore.IndirectionTheorySep.star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.IndirectionTheorySep.star@tok @x0) @x1))
    :qid token_correspondence_PulseCore.IndirectionTheorySep.star))
  :named token_correspondence_PulseCore.IndirectionTheorySep.star))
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
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(96,4-96,15); use=PulseCore.IndirectionTheorySep.fsti(96,4-96,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
     (HasType (PulseCore.IndirectionTheorySep.affine_prop @x0) Prims.prop))
    :pattern ((PulseCore.IndirectionTheorySep.affine_prop @x0))
    :qid typing_PulseCore.IndirectionTheorySep.affine_prop))
  :named typing_PulseCore.IndirectionTheorySep.affine_prop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.current_loc; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(30,4-30,15); use=PulseCore.IndirectionTheorySep.fsti(30,4-30,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.current_loc @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.IndirectionTheorySep.current_loc @x0))
    :qid typing_PulseCore.IndirectionTheorySep.current_loc))
  :named typing_PulseCore.IndirectionTheorySep.current_loc))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.disjoint; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(75,4-75,12); use=PulseCore.IndirectionTheorySep.fsti(75,4-75,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 PulseCore.IndirectionTheorySep.mem))
     (HasType
      (PulseCore.IndirectionTheorySep.disjoint @x0 @x1)
      (Tm_refine_8a830e7b3727d3f557d4531eef1b4e7b @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.disjoint @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.disjoint))
  :named typing_PulseCore.IndirectionTheorySep.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.emp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(58,4-58,7); use=PulseCore.IndirectionTheorySep.fsti(58,4-58,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.IndirectionTheorySep.emp @u0) PulseCore.IndirectionTheorySep.slprop)
    :pattern ((PulseCore.IndirectionTheorySep.emp @u0))
    :qid typing_PulseCore.IndirectionTheorySep.emp))
  :named typing_PulseCore.IndirectionTheorySep.emp))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.interp; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(99,4-99,10); use=PulseCore.IndirectionTheorySep.fsti(99,4-99,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
     (HasType (PulseCore.IndirectionTheorySep.interp @x0) Tm_refine_bf59097bad3926d435ba6fbc6b23dd50))
    :pattern ((PulseCore.IndirectionTheorySep.interp @x0))
    :qid typing_PulseCore.IndirectionTheorySep.interp))
  :named typing_PulseCore.IndirectionTheorySep.interp))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,4-79,8); use=PulseCore.IndirectionTheorySep.fsti(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)))
     (HasType
      (PulseCore.IndirectionTheorySep.join @x0 @x1)
      (Tm_refine_bfee3778b686fcf14598957384df16da @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.join @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.join))
  :named typing_PulseCore.IndirectionTheorySep.join))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.level; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(28,4-28,9); use=PulseCore.IndirectionTheorySep.fsti(28,4-28,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.level @x0) Prims.nat))
    :pattern ((PulseCore.IndirectionTheorySep.level @x0))
    :qid typing_PulseCore.IndirectionTheorySep.level))
  :named typing_PulseCore.IndirectionTheorySep.level))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType PulseCore.IndirectionTheorySep.mem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.slprop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.slprop
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.split_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(123,4-123,13); use=PulseCore.IndirectionTheorySep.fsti(123,4-123,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x2 (Tm_refine_eb84cbcbb69c41d0aa1ccbbc3ea91e64 @x0 @x1)))
     (HasType
      (PulseCore.IndirectionTheorySep.split_mem @x0 @x1 @x2)
      (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x2 @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.split_mem @x0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheorySep.split_mem))
  :named typing_PulseCore.IndirectionTheorySep.split_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.star; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(60,4-60,8); use=PulseCore.IndirectionTheorySep.fsti(60,4-60,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
      (HasType @x1 PulseCore.IndirectionTheorySep.slprop))
     (HasType (PulseCore.IndirectionTheorySep.star @x0 @x1) PulseCore.IndirectionTheorySep.slprop))
    :pattern ((PulseCore.IndirectionTheorySep.star @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.star))
  :named typing_PulseCore.IndirectionTheorySep.star))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (HasType
   PulseCore.IndirectionTheorySep.timeless_mem
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.IndirectionTheorySep.timeless_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.timeless_mem_of; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(27,4-27,19); use=PulseCore.IndirectionTheorySep.fsti(27,4-27,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType
      (PulseCore.IndirectionTheorySep.timeless_mem_of @x0)
      PulseCore.IndirectionTheorySep.timeless_mem))
    :pattern ((PulseCore.IndirectionTheorySep.timeless_mem_of @x0))
    :qid typing_PulseCore.IndirectionTheorySep.timeless_mem_of))
  :named typing_PulseCore.IndirectionTheorySep.timeless_mem_of))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid typing_PulseCore.MemoryAlt.mem))
  :named typing_PulseCore.MemoryAlt.mem))
; typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0)
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
    :pattern ((Tm_abs_403f7ffa43db7afe882f75e016abc4cd @x0))
    :qid typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
  :named typing_Tm_abs_403f7ffa43db7afe882f75e016abc4cd))
; typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.affine_prop; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(97,9-97,63); use=PulseCore.IndirectionTheorySep.fsti(97,9-97,63)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x0 @x1)
     Tm_arrow_eddfde226c1bdc1fcf5d4b07b44a2bca)
    :pattern ((Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c @x0 @x1))
    :qid typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
  :named typing_Tm_abs_7732651f50e7dd4f1fde9f0b09fbea8c))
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

(declare-fun Tm_refine_00511dd4ab1f37098173777c01d50179 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(41,33-41,85); use=PulseCore.IndirectionTheoryActions.fst(41,33-41,85)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_00511dd4ab1f37098173777c01d50179))
  :named refinement_kinding_Tm_refine_00511dd4ab1f37098173777c01d50179))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(41,33-41,85); use=PulseCore.IndirectionTheoryActions.fst(41,33-41,85)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_00511dd4ab1f37098173777c01d50179 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Ghost.erased
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem))
      ;; def=PulseCore.IndirectionTheoryActions.fst(41,49-41,82); use=PulseCore.IndirectionTheoryActions.fst(41,49-41,82)
      (Valid
       ;; def=PulseCore.IndirectionTheoryActions.fst(41,49-41,82); use=PulseCore.IndirectionTheoryActions.fst(41,49-41,82)
       (ApplyTT
        (ApplyTT
         PulseCore.IndirectionTheorySep.interp@tok
         (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star @x2 @x3) @x4))
        (FStar.Ghost.reveal
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_00511dd4ab1f37098173777c01d50179 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_00511dd4ab1f37098173777c01d50179))
  :named refinement_interpretation_Tm_refine_00511dd4ab1f37098173777c01d50179))
; haseq for Tm_refine_00511dd4ab1f37098173777c01d50179
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheoryActions.fst(41,33-41,85); use=PulseCore.IndirectionTheoryActions.fst(41,33-41,85)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (FStar.Ghost.erased
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        PulseCore.IndirectionTheorySep.mem))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2))))
    :qid haseqTm_refine_00511dd4ab1f37098173777c01d50179))
  :named haseqTm_refine_00511dd4ab1f37098173777c01d50179))
(declare-fun Tm_refine_def6c8df220214828c37f1f447bfcd23 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_def6c8df220214828c37f1f447bfcd23))
  :named refinement_kinding_Tm_refine_def6c8df220214828c37f1f447bfcd23))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
       (PulseCore.IndirectionTheorySep.disjoint
        (FStar.Ghost.reveal
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem
         @x2)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x2)))
    :qid refinement_interpretation_Tm_refine_def6c8df220214828c37f1f447bfcd23))
  :named refinement_interpretation_Tm_refine_def6c8df220214828c37f1f447bfcd23))
; haseq for Tm_refine_def6c8df220214828c37f1f447bfcd23
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x0))))
    :qid haseqTm_refine_def6c8df220214828c37f1f447bfcd23))
  :named haseqTm_refine_def6c8df220214828c37f1f447bfcd23))
(declare-fun Tm_refine_89d739a6255a3071367f54fed071a88f (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_89d739a6255a3071367f54fed071a88f @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_89d739a6255a3071367f54fed071a88f @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_89d739a6255a3071367f54fed071a88f))
  :named refinement_kinding_Tm_refine_89d739a6255a3071367f54fed071a88f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_89d739a6255a3071367f54fed071a88f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
      (=
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x1)
       (PulseCore.BaseHeapSig.join_mem
        (U_succ (U_succ (U_succ U_zero)))
        (PulseCore.IndirectionTheorySep.timeless_mem_of
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          @x2))
        (PulseCore.IndirectionTheorySep.timeless_mem_of
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_89d739a6255a3071367f54fed071a88f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_89d739a6255a3071367f54fed071a88f))
  :named refinement_interpretation_Tm_refine_89d739a6255a3071367f54fed071a88f))
; haseq for Tm_refine_89d739a6255a3071367f54fed071a88f
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(80,2-80,85); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_89d739a6255a3071367f54fed071a88f @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_89d739a6255a3071367f54fed071a88f @x0 @x1))))
    :qid haseqTm_refine_89d739a6255a3071367f54fed071a88f))
  :named haseqTm_refine_89d739a6255a3071367f54fed071a88f))














(declare-fun Tm_refine_664dc46af0ace23e5c0c6ab2047c437a (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x0 @x1 @x2 @x3)
     (Tm_type
      (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x0 @x1 @x2 @x3)
       (Tm_type
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid refinement_kinding_Tm_refine_664dc46af0ace23e5c0c6ab2047c437a))
  :named refinement_kinding_Tm_refine_664dc46af0ace23e5c0c6ab2047c437a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)))
      (let ((@lb6 @x1))
       ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-131,14); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
       (and
        ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
         (PulseCore.IndirectionTheorySep.disjoint
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(127,4-127,24); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (=
         (FStar.Ghost.reveal
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          PulseCore.IndirectionTheorySep.mem
          @x2)
         (PulseCore.IndirectionTheorySep.join
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(128,4-128,22); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (=
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(128,26-128,44); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (=
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))
         (PulseCore.IndirectionTheorySep.level
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(129,4-129,34); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (=
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(129,38-129,68); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (=
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))
         (PulseCore.IndirectionTheorySep.current_loc
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           @x2)))
        ;; def=PulseCore.IndirectionTheorySep.fsti(130,4-130,14); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(130,4-130,14); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
         (ApplyTT
          (ApplyTT PulseCore.IndirectionTheorySep.interp@tok @x3)
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))))
        ;; def=PulseCore.IndirectionTheorySep.fsti(131,4-131,14); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
        (Valid
         ;; def=PulseCore.IndirectionTheorySep.fsti(131,4-131,14); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
         (ApplyTT
          (ApplyTT
           PulseCore.IndirectionTheorySep.interp@tok
           (PulseCore.IndirectionTheorySep.star @x4 @x5))
          (FStar.Ghost.reveal
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.IndirectionTheorySep.mem
           (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_664dc46af0ace23e5c0c6ab2047c437a))
  :named refinement_interpretation_Tm_refine_664dc46af0ace23e5c0c6ab2047c437a))
; haseq for Tm_refine_664dc46af0ace23e5c0c6ab2047c437a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
       (FStar.Pervasives.Native.tuple2
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         PulseCore.IndirectionTheorySep.mem)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ (U_succ (U_succ (U_succ U_zero)))))
        (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_664dc46af0ace23e5c0c6ab2047c437a))
  :named haseqTm_refine_664dc46af0ace23e5c0c6ab2047c437a))

















; Encoding query formula : forall (pp: PulseCore.IndirectionTheorySep.slprop)
;   (qq: PulseCore.IndirectionTheorySep.slprop)
;   (rr: PulseCore.IndirectionTheorySep.slprop)
;   (s:
;   FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;     { PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;                 pp
;                 qq)
;             rr)
;         s }).
;   (forall (res:
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;       (b:
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;       res == b ==>
;       (forall (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;           (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;           (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;           b == (b, b, b) ==>
;           (PulseCore.IndirectionTheorySep.disjoint b b ==>
;             (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                 b == any_result ==>
;                 (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                     b == any_result ==>
;                     (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                         b == any_result ==> PulseCore.IndirectionTheorySep.disjoint b b)))) /\
;           (PulseCore.IndirectionTheorySep.disjoint b b /\
;             PulseCore.IndirectionTheorySep.disjoint b (PulseCore.IndirectionTheorySep.join b b) ==>
;             (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                 s == any_result ==>
;                 (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                     b == any_result ==>
;                     (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                         b == any_result ==>
;                         (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                             b == any_result ==>
;                             PulseCore.IndirectionTheorySep.disjoint b b /\
;                             (forall (return_val:
;                                 m1:
;                                 PulseCore.IndirectionTheorySep.mem
;                                   {PulseCore.IndirectionTheorySep.disjoint b m1}).
;                                 return_val == b ==>
;                                 b == return_val ==>
;                                 (forall (any_result:
;                                     n:
;                                     PulseCore.IndirectionTheorySep.mem
;                                       { PulseCore.IndirectionTheorySep.timeless_mem_of n ==
;                                         PulseCore.BaseHeapSig.join_mem (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                               b)
;                                           (PulseCore.IndirectionTheorySep.timeless_mem_of b) }).
;                                     PulseCore.IndirectionTheorySep.join b b == any_result ==>
;                                     PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.join
;                                           b
;                                           b) ==
;                                     PulseCore.BaseHeapSig.join_mem (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                           b)
;                                       (PulseCore.IndirectionTheorySep.timeless_mem_of b) ==>
;                                     PulseCore.IndirectionTheorySep.disjoint b
;                                       (PulseCore.IndirectionTheorySep.join b b)))))))))) /\
;   (forall (b:
;       Prims.squash (PulseCore.Semantics.associative PulseCore.IndirectionTheorySep.star /\
;           PulseCore.Semantics.commutative PulseCore.IndirectionTheorySep.star /\
;           PulseCore.Semantics.is_unit PulseCore.IndirectionTheorySep.emp
;             PulseCore.IndirectionTheorySep.star))
;       (any_result:
;       Prims.squash (PulseCore.Semantics.associative PulseCore.IndirectionTheorySep.star /\
;           PulseCore.Semantics.commutative PulseCore.IndirectionTheorySep.star /\
;           PulseCore.Semantics.is_unit PulseCore.IndirectionTheorySep.emp
;             PulseCore.IndirectionTheorySep.star)).
;       (forall (res:
;           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;           (b:
;           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;           res == b ==>
;           (forall (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;               (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;               b == (b, b) ==>
;               PulseCore.IndirectionTheorySep.disjoint b b ==>
;               (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                   s == any_result ==>
;                   (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                       b == any_result ==>
;                       (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                           b == any_result ==> PulseCore.IndirectionTheorySep.disjoint b b))))) /\
;       (PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;                   pp
;                   qq)
;               rr)
;           s ==>
;         PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star pp
;               (PulseCore.IndirectionTheorySep.star qq rr))
;           s) /\
;       (forall (any_result:
;           s:
;           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;             { PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star (PulseCore.IndirectionTheorySep.star
;                         pp
;                         qq)
;                     rr)
;                 s }).
;           s == any_result ==>
;           (forall (any_result:
;               res:
;               (FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                 FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                 { (let l, r = res in
;                     PulseCore.IndirectionTheorySep.disjoint l r /\
;                     s == PulseCore.IndirectionTheorySep.join l r /\
;                     PulseCore.IndirectionTheorySep.level l == PulseCore.IndirectionTheorySep.level s /\
;                     PulseCore.IndirectionTheorySep.level r == PulseCore.IndirectionTheorySep.level s /\
;                     PulseCore.IndirectionTheorySep.current_loc l ==
;                     PulseCore.IndirectionTheorySep.current_loc s /\
;                     PulseCore.IndirectionTheorySep.current_loc r ==
;                     PulseCore.IndirectionTheorySep.current_loc s /\
;                     PulseCore.IndirectionTheorySep.interp pp l /\
;                     PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star qq rr
;                       )
;                       r)
;                   <:
;                   Prims.prop }).
;               PulseCore.IndirectionTheorySep.split_mem pp
;                 (PulseCore.IndirectionTheorySep.star qq rr)
;                 s ==
;               any_result ==>
;               (forall (return_val:
;                   res:
;                   (FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                     FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                     { (let l, r = res in
;                         PulseCore.IndirectionTheorySep.disjoint l r /\
;                         s == PulseCore.IndirectionTheorySep.join l r /\
;                         PulseCore.IndirectionTheorySep.level l ==
;                         PulseCore.IndirectionTheorySep.level s /\
;                         PulseCore.IndirectionTheorySep.level r ==
;                         PulseCore.IndirectionTheorySep.level s /\
;                         PulseCore.IndirectionTheorySep.current_loc l ==
;                         PulseCore.IndirectionTheorySep.current_loc s /\
;                         PulseCore.IndirectionTheorySep.current_loc r ==
;                         PulseCore.IndirectionTheorySep.current_loc s /\
;                         PulseCore.IndirectionTheorySep.interp pp l /\
;                         PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star qq
;                               rr)
;                           r)
;                       <:
;                       Prims.prop }).
;                   return_val ==
;                   PulseCore.IndirectionTheorySep.split_mem pp
;                     (PulseCore.IndirectionTheorySep.star qq rr)
;                     s ==>
;                   PulseCore.IndirectionTheorySep.split_mem pp
;                     (PulseCore.IndirectionTheorySep.star qq rr)
;                     s ==
;                   return_val ==>
;                   (forall (res:
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                       (b:
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                       FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;                       res == b ==>
;                       (forall (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                           (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                           (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;                           b == (b, b, b) ==>
;                           (PulseCore.IndirectionTheorySep.disjoint b b ==>
;                             (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                 b == any_result ==>
;                                 (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                     b == any_result ==>
;                                     (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                         b == any_result ==>
;                                         PulseCore.IndirectionTheorySep.disjoint b b)))) /\
;                           (PulseCore.IndirectionTheorySep.disjoint b b /\
;                             PulseCore.IndirectionTheorySep.disjoint b
;                               (PulseCore.IndirectionTheorySep.join b b) ==>
;                             (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                 s == any_result ==>
;                                 (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                     b == any_result ==>
;                                     (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                         b == any_result ==>
;                                         (forall (any_result: PulseCore.IndirectionTheorySep.mem).
;                                             b == any_result ==>
;                                             PulseCore.IndirectionTheorySep.disjoint b b /\
;                                             (forall (return_val:
;                                                 m1:
;                                                 PulseCore.IndirectionTheorySep.mem
;                                                   {PulseCore.IndirectionTheorySep.disjoint b m1}).
;                                                 return_val == b ==>
;                                                 b == return_val ==>
;                                                 (forall (any_result:
;                                                     n:
;                                                     PulseCore.IndirectionTheorySep.mem
;                                                       { PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                           n ==
;                                                         PulseCore.BaseHeapSig.join_mem (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                               b)
;                                                           (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                               b) }).
;                                                     PulseCore.IndirectionTheorySep.join b b ==
;                                                     any_result ==>
;                                                     PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.join
;                                                           b
;                                                           b) ==
;                                                     PulseCore.BaseHeapSig.join_mem (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                           b)
;                                                       (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                           b) ==>
;                                                     PulseCore.IndirectionTheorySep.disjoint b
;                                                       (PulseCore.IndirectionTheorySep.join b b))))))
;                             )))) /\
;                   (forall (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                       (b: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;                       return_val == (b, b) ==>
;                       PulseCore.IndirectionTheorySep.interp (PulseCore.IndirectionTheorySep.star qq
;                             rr)
;                         b /\
;                       (forall (any_result: FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;                           b == any_result ==>
;                           (forall (any_result:
;                               res:
;                               (FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                 FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                 { (let l, r = res in
;                                     PulseCore.IndirectionTheorySep.disjoint l r /\
;                                     b == PulseCore.IndirectionTheorySep.join l r /\
;                                     PulseCore.IndirectionTheorySep.level l ==
;                                     PulseCore.IndirectionTheorySep.level b /\
;                                     PulseCore.IndirectionTheorySep.level r ==
;                                     PulseCore.IndirectionTheorySep.level b /\
;                                     PulseCore.IndirectionTheorySep.current_loc l ==
;                                     PulseCore.IndirectionTheorySep.current_loc b /\
;                                     PulseCore.IndirectionTheorySep.current_loc r ==
;                                     PulseCore.IndirectionTheorySep.current_loc b /\
;                                     PulseCore.IndirectionTheorySep.interp qq l /\
;                                     PulseCore.IndirectionTheorySep.interp rr r)
;                                   <:
;                                   Prims.prop }).
;                               PulseCore.IndirectionTheorySep.split_mem qq rr b == any_result ==>
;                               (forall (return_val:
;                                   res:
;                                   (FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                     FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                     { (let l, r = res in
;                                         PulseCore.IndirectionTheorySep.disjoint l r /\
;                                         b == PulseCore.IndirectionTheorySep.join l r /\
;                                         PulseCore.IndirectionTheorySep.level l ==
;                                         PulseCore.IndirectionTheorySep.level b /\
;                                         PulseCore.IndirectionTheorySep.level r ==
;                                         PulseCore.IndirectionTheorySep.level b /\
;                                         PulseCore.IndirectionTheorySep.current_loc l ==
;                                         PulseCore.IndirectionTheorySep.current_loc b /\
;                                         PulseCore.IndirectionTheorySep.current_loc r ==
;                                         PulseCore.IndirectionTheorySep.current_loc b /\
;                                         PulseCore.IndirectionTheorySep.interp qq l /\
;                                         PulseCore.IndirectionTheorySep.interp rr r)
;                                       <:
;                                       Prims.prop }).
;                                   return_val == PulseCore.IndirectionTheorySep.split_mem qq rr b ==>
;                                   PulseCore.IndirectionTheorySep.split_mem qq rr b == return_val ==>
;                                   (forall (any_result:
;                                       FStar.Ghost.erased (FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;                                            &
;                                           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)).
;                                       PulseCore.IndirectionTheorySep.split_mem qq rr b == any_result ==>
;                                       (forall (b:
;                                           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                           FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem).
;                                           (b,
;                                           FStar.Pervasives.Native.fst any_result,
;                                           FStar.Pervasives.Native.snd any_result) ==
;                                           b ==>
;                                           (forall (res:
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                               (b:
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem &
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                             .
;                                               res == b ==>
;                                               (forall (b:
;                                                   FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;                                                   )
;                                                   (b:
;                                                   FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;                                                   )
;                                                   (b:
;                                                   FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem
;                                                   ).
;                                                   b == (b, b, b) ==>
;                                                   (PulseCore.IndirectionTheorySep.disjoint b b ==>
;                                                     (forall (any_result:
;                                                         PulseCore.IndirectionTheorySep.mem).
;                                                         b == any_result ==>
;                                                         (forall (any_result:
;                                                             PulseCore.IndirectionTheorySep.mem).
;                                                             b == any_result ==>
;                                                             (forall (any_result:
;                                                                 PulseCore.IndirectionTheorySep.mem).
;                                                                 b == any_result ==>
;                                                                 PulseCore.IndirectionTheorySep.disjoint
;                                                                   b
;                                                                   b)))) /\
;                                                   (PulseCore.IndirectionTheorySep.disjoint b b /\
;                                                     PulseCore.IndirectionTheorySep.disjoint b
;                                                       (PulseCore.IndirectionTheorySep.join b b) ==>
;                                                     (forall (any_result:
;                                                         PulseCore.IndirectionTheorySep.mem).
;                                                         s == any_result ==>
;                                                         (forall (any_result:
;                                                             PulseCore.IndirectionTheorySep.mem).
;                                                             b == any_result ==>
;                                                             (forall (any_result:
;                                                                 PulseCore.IndirectionTheorySep.mem).
;                                                                 b == any_result ==>
;                                                                 (forall (any_result:
;                                                                     PulseCore.IndirectionTheorySep.mem)
;                                                                   .
;                                                                     b == any_result ==>
;                                                                     PulseCore.IndirectionTheorySep.disjoint
;                                                                       b
;                                                                       b /\
;                                                                     (forall (return_val:
;                                                                         m1:
;                                                                         PulseCore.IndirectionTheorySep.mem
;                                                                           { PulseCore.IndirectionTheorySep.disjoint
;                                                                               b
;                                                                               m1 }).
;                                                                         return_val == b ==>
;                                                                         b == return_val ==>
;                                                                         (forall (any_result:
;                                                                             n:
;                                                                             PulseCore.IndirectionTheorySep.mem
;                                                                               { PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                                   n ==
;                                                                                 PulseCore.BaseHeapSig.join_mem
;                                                                                   (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                                       b)
;                                                                                   (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                                       b) }).
;                                                                             PulseCore.IndirectionTheorySep.join
;                                                                               b
;                                                                               b ==
;                                                                             any_result ==>
;                                                                             PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                               (PulseCore.IndirectionTheorySep.join
;                                                                                   b
;                                                                                   b) ==
;                                                                             PulseCore.BaseHeapSig.join_mem
;                                                                               (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                                   b)
;                                                                               (PulseCore.IndirectionTheorySep.timeless_mem_of
;                                                                                   b) ==>
;                                                                             PulseCore.IndirectionTheorySep.disjoint
;                                                                               b
;                                                                               (PulseCore.IndirectionTheorySep.join
;                                                                                   b
;                                                                                   b)))))))))) /\
;                                           (forall (b:
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                               (b:
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                               (b:
;                                               FStar.Ghost.erased PulseCore.IndirectionTheorySep.mem)
;                                             .
;                                               b == (b, b, b) ==>
;                                               PulseCore.IndirectionTheorySep.disjoint b b /\
;                                               PulseCore.IndirectionTheorySep.disjoint b
;                                                 (PulseCore.IndirectionTheorySep.join b b) /\
;                                               s ==
;                                               PulseCore.IndirectionTheorySep.join b
;                                                 (PulseCore.IndirectionTheorySep.join b b) /\
;                                               PulseCore.IndirectionTheorySep.interp pp b /\
;                                               PulseCore.IndirectionTheorySep.interp qq b /\
;                                               PulseCore.IndirectionTheorySep.interp rr b)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split_mem3’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x1 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x2 PulseCore.IndirectionTheorySep.slprop)
       (HasType @x3 (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(42,2-56,9)
      (and
       ;; def=PulseCore.IndirectionTheoryActions.fst(52,2-56,9); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
       (forall ((@x4 Term) (@x5 Term))
        (! (implies
          (and
           (HasType
            @x4
            (FStar.Pervasives.Native.tuple3
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)))
           (HasType
            @x5
            (FStar.Pervasives.Native.tuple3
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)
             (FStar.Ghost.erased
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              PulseCore.IndirectionTheorySep.mem)))
           ;; def=PulseCore.IndirectionTheoryActions.fst(42,2-43,15); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
           (= @x4 @x5))
          ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
          (forall ((@x6 Term))
           (! (implies
             (HasType
              @x6
              (FStar.Ghost.erased
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               PulseCore.IndirectionTheorySep.mem))
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
             (forall ((@x7 Term))
              (! (implies
                (HasType
                 @x7
                 (FStar.Ghost.erased
                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                  PulseCore.IndirectionTheorySep.mem))
                ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType
                     @x8
                     (FStar.Ghost.erased
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      PulseCore.IndirectionTheorySep.mem))
                    ;; def=PulseCore.IndirectionTheoryActions.fst(43,8-43,15); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                    (=
                     @x5
                     (FStar.Pervasives.Native.Mktuple3
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (FStar.Ghost.erased
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       PulseCore.IndirectionTheorySep.mem)
                      (FStar.Ghost.erased
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       PulseCore.IndirectionTheorySep.mem)
                      (FStar.Ghost.erased
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       PulseCore.IndirectionTheorySep.mem)
                      @x6
                      @x7
                      @x8)))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                   (and
                    (implies
                     ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                     (Valid
                      ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                      (PulseCore.IndirectionTheorySep.disjoint
                       (FStar.Ghost.reveal
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        PulseCore.IndirectionTheorySep.mem
                        @x7)
                       (FStar.Ghost.reveal
                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                        PulseCore.IndirectionTheorySep.mem
                        @x8)))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 PulseCore.IndirectionTheorySep.mem)
                         ;; def=PulseCore.IndirectionTheorySep.fsti(75,14-75,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                         (=
                          (FStar.Ghost.reveal
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem
                           @x6)
                          @x9))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 PulseCore.IndirectionTheorySep.mem)
                            ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                            (=
                             (FStar.Ghost.reveal
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              PulseCore.IndirectionTheorySep.mem
                              @x7)
                             @x10))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 PulseCore.IndirectionTheorySep.mem)
                               ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                               (=
                                (FStar.Ghost.reveal
                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                 PulseCore.IndirectionTheorySep.mem
                                 @x8)
                                @x11))
                              ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(46,23-46,24)
                              (or
                               label_1
                               ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                               (Valid
                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                (PulseCore.IndirectionTheorySep.disjoint
                                 (FStar.Ghost.reveal
                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                  PulseCore.IndirectionTheorySep.mem
                                  @x7)
                                 (FStar.Ghost.reveal
                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                  PulseCore.IndirectionTheorySep.mem
                                  @x8)))))
                             :qid @query.7)))
                          :qid @query.6)))
                       :qid @query.5)))
                    (implies
                     ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                     (and
                      ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                      (Valid
                       ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                       (PulseCore.IndirectionTheorySep.disjoint
                        (FStar.Ghost.reveal
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         PulseCore.IndirectionTheorySep.mem
                         @x7)
                        (FStar.Ghost.reveal
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         PulseCore.IndirectionTheorySep.mem
                         @x8)))
                      ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                      (Valid
                       ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                       (PulseCore.IndirectionTheorySep.disjoint
                        (FStar.Ghost.reveal
                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                         PulseCore.IndirectionTheorySep.mem
                         @x6)
                        (PulseCore.IndirectionTheorySep.join
                         (FStar.Ghost.reveal
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          PulseCore.IndirectionTheorySep.mem
                          @x7)
                         (FStar.Ghost.reveal
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          PulseCore.IndirectionTheorySep.mem
                          @x8)))))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 PulseCore.IndirectionTheorySep.mem)
                         ;; def=Prims.fst(160,41-160,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                         (=
                          (FStar.Ghost.reveal
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem
                           @x3)
                          @x9))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 PulseCore.IndirectionTheorySep.mem)
                            ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                            (=
                             (FStar.Ghost.reveal
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              PulseCore.IndirectionTheorySep.mem
                              @x6)
                             @x10))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 PulseCore.IndirectionTheorySep.mem)
                               ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                               (=
                                (FStar.Ghost.reveal
                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                 PulseCore.IndirectionTheorySep.mem
                                 @x7)
                                @x11))
                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                              (forall ((@x12 Term))
                               (! (implies
                                 (and
                                  (HasType @x12 PulseCore.IndirectionTheorySep.mem)
                                  ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                  (=
                                   (FStar.Ghost.reveal
                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                    PulseCore.IndirectionTheorySep.mem
                                    @x8)
                                   @x12))
                                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                 (and
                                  ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,31-47,32)
                                  (or
                                   label_2
                                   ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                   (Valid
                                    ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                    (PulseCore.IndirectionTheorySep.disjoint
                                     (FStar.Ghost.reveal
                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                      PulseCore.IndirectionTheorySep.mem
                                      @x7)
                                     (FStar.Ghost.reveal
                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                      PulseCore.IndirectionTheorySep.mem
                                      @x8))))
                                  ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType @x13 (Tm_refine_def6c8df220214828c37f1f447bfcd23 @x7))
                                      ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                      (=
                                       @x13
                                       (FStar.Ghost.reveal
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.IndirectionTheorySep.mem
                                        @x8))
                                      ;; def=PulseCore.IndirectionTheorySep.fsti(79,19-79,21); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                      (=
                                       (FStar.Ghost.reveal
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.IndirectionTheorySep.mem
                                        @x8)
                                       @x13))
                                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x14
                                          (Tm_refine_89d739a6255a3071367f54fed071a88f @x7 @x8))
                                         ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                         (=
                                          (PulseCore.IndirectionTheorySep.join
                                           (FStar.Ghost.reveal
                                            (U_succ (U_succ (U_succ (U_succ U_zero))))
                                            PulseCore.IndirectionTheorySep.mem
                                            @x7)
                                           (FStar.Ghost.reveal
                                            (U_succ (U_succ (U_succ (U_succ U_zero))))
                                            PulseCore.IndirectionTheorySep.mem
                                            @x8))
                                          @x14)
                                         ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                         (=
                                          (PulseCore.IndirectionTheorySep.timeless_mem_of
                                           (PulseCore.IndirectionTheorySep.join
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x7)
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x8)))
                                          (PulseCore.BaseHeapSig.join_mem
                                           (U_succ (U_succ (U_succ U_zero)))
                                           (PulseCore.IndirectionTheorySep.timeless_mem_of
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x7))
                                           (PulseCore.IndirectionTheorySep.timeless_mem_of
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x8)))))
                                        ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,23-47,33)
                                        (or
                                         label_3
                                         ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                         (Valid
                                          ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                          (PulseCore.IndirectionTheorySep.disjoint
                                           (FStar.Ghost.reveal
                                            (U_succ (U_succ (U_succ (U_succ U_zero))))
                                            PulseCore.IndirectionTheorySep.mem
                                            @x6)
                                           (PulseCore.IndirectionTheorySep.join
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x7)
                                            (FStar.Ghost.reveal
                                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                                             PulseCore.IndirectionTheorySep.mem
                                             @x8))))))
                                       :qid @query.13)))
                                    :qid @query.12))))
                                :qid @query.11)))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8)))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_76f79c571fd1c6934619552678badbcf)
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Tm_refine_76f79c571fd1c6934619552678badbcf)
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
             (and
              ;; def=PulseCore.IndirectionTheoryActions.fst(52,13-56,9); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple2
                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                    (FStar.Ghost.erased
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     PulseCore.IndirectionTheorySep.mem)
                    (FStar.Ghost.erased
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     PulseCore.IndirectionTheorySep.mem)))
                  (HasType
                   @x7
                   (FStar.Pervasives.Native.tuple2
                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                    (FStar.Ghost.erased
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     PulseCore.IndirectionTheorySep.mem)
                    (FStar.Ghost.erased
                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                     PulseCore.IndirectionTheorySep.mem)))
                  ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-125,12); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                  (= @x6 @x7))
                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType
                     @x8
                     (FStar.Ghost.erased
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      PulseCore.IndirectionTheorySep.mem))
                    ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType
                         @x9
                         (FStar.Ghost.erased
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          PulseCore.IndirectionTheorySep.mem))
                        ;; def=PulseCore.IndirectionTheorySep.fsti(125,8-125,12); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                        (=
                         @x7
                         (FStar.Pervasives.Native.Mktuple2
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                          (FStar.Ghost.erased
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem)
                          (FStar.Ghost.erased
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem)
                          @x8
                          @x9))
                        ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                        (Valid
                         ;; def=PulseCore.IndirectionTheorySep.fsti(126,4-126,16); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                         (PulseCore.IndirectionTheorySep.disjoint
                          (FStar.Ghost.reveal
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem
                           @x8)
                          (FStar.Ghost.reveal
                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                           PulseCore.IndirectionTheorySep.mem
                           @x9))))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType @x10 PulseCore.IndirectionTheorySep.mem)
                           ;; def=Prims.fst(160,41-160,42); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                           (=
                            (FStar.Ghost.reveal
                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                             PulseCore.IndirectionTheorySep.mem
                             @x3)
                            @x10))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 PulseCore.IndirectionTheorySep.mem)
                              ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-125,9); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                              (=
                               (FStar.Ghost.reveal
                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                PulseCore.IndirectionTheorySep.mem
                                @x8)
                               @x11))
                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 PulseCore.IndirectionTheorySep.mem)
                                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-125,12); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                                 (=
                                  (FStar.Ghost.reveal
                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                   PulseCore.IndirectionTheorySep.mem
                                   @x9)
                                  @x12))
                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                                (or
                                 label_4
                                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                                 (Valid
                                  ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,24)
                                  (PulseCore.IndirectionTheorySep.disjoint
                                   (FStar.Ghost.reveal
                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                    PulseCore.IndirectionTheorySep.mem
                                    @x8)
                                   (FStar.Ghost.reveal
                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                    PulseCore.IndirectionTheorySep.mem
                                    @x9)))))
                               :qid @query.21)))
                            :qid @query.20)))
                         :qid @query.19)))
                      :qid @query.18)))
                   :qid @query.17)))
                :qid @query.16))
              (implies
               ;; def=PulseCore.IndirectionTheoryActions.fst(41,49-41,82); use=PulseCore.IndirectionTheoryActions.fst(53,43-53,44)
               (Valid
                ;; def=PulseCore.IndirectionTheoryActions.fst(41,49-41,82); use=PulseCore.IndirectionTheoryActions.fst(53,43-53,44)
                (ApplyTT
                 (ApplyTT
                  PulseCore.IndirectionTheorySep.interp@tok
                  (PulseCore.IndirectionTheorySep.star
                   (PulseCore.IndirectionTheorySep.star @x0 @x1)
                   @x2))
                 (FStar.Ghost.reveal
                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                  PulseCore.IndirectionTheorySep.mem
                  @x3)))
               ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(53,43-53,44)
               (or
                label_5
                ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(53,43-53,44)
                (Valid
                 ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(53,43-53,44)
                 (ApplyTT
                  (ApplyTT
                   PulseCore.IndirectionTheorySep.interp@tok
                   (PulseCore.IndirectionTheorySep.star
                    @x0
                    (PulseCore.IndirectionTheorySep.star @x1 @x2)))
                  (FStar.Ghost.reveal
                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                   PulseCore.IndirectionTheorySep.mem
                   @x3)))))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_00511dd4ab1f37098173777c01d50179 @x0 @x1 @x2))
                  ;; def=PulseCore.IndirectionTheorySep.fsti(123,37-123,38); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                  (= @x3 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x3 @x0 @x1 @x2))
                     ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheoryActions.fst(53,15-53,44)
                     (=
                      (PulseCore.IndirectionTheorySep.split_mem
                       @x0
                       (PulseCore.IndirectionTheorySep.star @x1 @x2)
                       @x3)
                      @x7))
                    ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (Tm_refine_664dc46af0ace23e5c0c6ab2047c437a @x3 @x0 @x1 @x2))
                        ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                        (=
                         @x8
                         (PulseCore.IndirectionTheorySep.split_mem
                          @x0
                          (PulseCore.IndirectionTheorySep.star @x1 @x2)
                          @x3))
                        ;; def=PulseCore.IndirectionTheoryActions.fst(53,6-53,44); use=PulseCore.IndirectionTheoryActions.fst(53,6-53,44)
                        (=
                         (PulseCore.IndirectionTheorySep.split_mem
                          @x0
                          (PulseCore.IndirectionTheorySep.star @x1 @x2)
                          @x3)
                         @x8))
                       ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                       (and
                        ;; def=PulseCore.IndirectionTheoryActions.fst(52,13-56,9); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                        (forall ((@x9 Term) (@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x9
                             (FStar.Pervasives.Native.tuple3
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)))
                            (HasType
                             @x10
                             (FStar.Pervasives.Native.tuple3
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)
                              (FStar.Ghost.erased
                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                               PulseCore.IndirectionTheorySep.mem)))
                            ;; def=PulseCore.IndirectionTheoryActions.fst(42,2-43,15); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                            (= @x9 @x10))
                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                           (forall ((@x11 Term))
                            (! (implies
                              (HasType
                               @x11
                               (FStar.Ghost.erased
                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                PulseCore.IndirectionTheorySep.mem))
                              ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                              (forall ((@x12 Term))
                               (! (implies
                                 (HasType
                                  @x12
                                  (FStar.Ghost.erased
                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                   PulseCore.IndirectionTheorySep.mem))
                                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x13
                                      (FStar.Ghost.erased
                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                       PulseCore.IndirectionTheorySep.mem))
                                     ;; def=PulseCore.IndirectionTheoryActions.fst(43,8-43,15); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                     (=
                                      @x10
                                      (FStar.Pervasives.Native.Mktuple3
                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                       (FStar.Ghost.erased
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.IndirectionTheorySep.mem)
                                       (FStar.Ghost.erased
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.IndirectionTheorySep.mem)
                                       (FStar.Ghost.erased
                                        (U_succ (U_succ (U_succ (U_succ U_zero))))
                                        PulseCore.IndirectionTheorySep.mem)
                                       @x11
                                       @x12
                                       @x13)))
                                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                    (and
                                     (implies
                                      ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                      (Valid
                                       ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                       (PulseCore.IndirectionTheorySep.disjoint
                                        (FStar.Ghost.reveal
                                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                                         PulseCore.IndirectionTheorySep.mem
                                         @x12)
                                        (FStar.Ghost.reveal
                                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                                         PulseCore.IndirectionTheorySep.mem
                                         @x13)))
                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                      (forall ((@x14 Term))
                                       (! (implies
                                         (and
                                          (HasType @x14 PulseCore.IndirectionTheorySep.mem)
                                          ;; def=PulseCore.IndirectionTheorySep.fsti(75,14-75,16); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                          (=
                                           (FStar.Ghost.reveal
                                            (U_succ (U_succ (U_succ (U_succ U_zero))))
                                            PulseCore.IndirectionTheorySep.mem
                                            @x11)
                                           @x14))
                                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 PulseCore.IndirectionTheorySep.mem)
                                             ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                             (=
                                              (FStar.Ghost.reveal
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               PulseCore.IndirectionTheorySep.mem
                                               @x12)
                                              @x15))
                                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 PulseCore.IndirectionTheorySep.mem)
                                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                (=
                                                 (FStar.Ghost.reveal
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem
                                                  @x13)
                                                 @x16))
                                               ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(46,23-46,24)
                                               (or
                                                label_6
                                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                (Valid
                                                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                 (PulseCore.IndirectionTheorySep.disjoint
                                                  (FStar.Ghost.reveal
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem
                                                   @x12)
                                                  (FStar.Ghost.reveal
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem
                                                   @x13)))))
                                              :qid @query.31)))
                                           :qid @query.30)))
                                        :qid @query.29)))
                                     (implies
                                      ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                      (and
                                       ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                       (Valid
                                        ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                        (PulseCore.IndirectionTheorySep.disjoint
                                         (FStar.Ghost.reveal
                                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                                          PulseCore.IndirectionTheorySep.mem
                                          @x12)
                                         (FStar.Ghost.reveal
                                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                                          PulseCore.IndirectionTheorySep.mem
                                          @x13)))
                                       ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                       (Valid
                                        ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                        (PulseCore.IndirectionTheorySep.disjoint
                                         (FStar.Ghost.reveal
                                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                                          PulseCore.IndirectionTheorySep.mem
                                          @x11)
                                         (PulseCore.IndirectionTheorySep.join
                                          (FStar.Ghost.reveal
                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                           PulseCore.IndirectionTheorySep.mem
                                           @x12)
                                          (FStar.Ghost.reveal
                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                           PulseCore.IndirectionTheorySep.mem
                                           @x13)))))
                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                      (forall ((@x14 Term))
                                       (! (implies
                                         (and
                                          (HasType @x14 PulseCore.IndirectionTheorySep.mem)
                                          ;; def=Prims.fst(160,41-160,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                          (=
                                           (FStar.Ghost.reveal
                                            (U_succ (U_succ (U_succ (U_succ U_zero))))
                                            PulseCore.IndirectionTheorySep.mem
                                            @x3)
                                           @x14))
                                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 PulseCore.IndirectionTheorySep.mem)
                                             ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                             (=
                                              (FStar.Ghost.reveal
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               PulseCore.IndirectionTheorySep.mem
                                               @x11)
                                              @x15))
                                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 PulseCore.IndirectionTheorySep.mem)
                                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                (=
                                                 (FStar.Ghost.reveal
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem
                                                  @x12)
                                                 @x16))
                                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                               (forall ((@x17 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x17 PulseCore.IndirectionTheorySep.mem)
                                                   ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                   (=
                                                    (FStar.Ghost.reveal
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     PulseCore.IndirectionTheorySep.mem
                                                     @x13)
                                                    @x17))
                                                  ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                  (and
                                                   ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,31-47,32)
                                                   (or
                                                    label_7
                                                    ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                    (Valid
                                                     ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                     (PulseCore.IndirectionTheorySep.disjoint
                                                      (FStar.Ghost.reveal
                                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                       PulseCore.IndirectionTheorySep.mem
                                                       @x12)
                                                      (FStar.Ghost.reveal
                                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                       PulseCore.IndirectionTheorySep.mem
                                                       @x13))))
                                                   ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                   (forall ((@x18 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x18
                                                        (Tm_refine_def6c8df220214828c37f1f447bfcd23
                                                         @x12))
                                                       ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                       (=
                                                        @x18
                                                        (FStar.Ghost.reveal
                                                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                         PulseCore.IndirectionTheorySep.mem
                                                         @x13))
                                                       ;; def=PulseCore.IndirectionTheorySep.fsti(79,19-79,21); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                       (=
                                                        (FStar.Ghost.reveal
                                                         (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                         PulseCore.IndirectionTheorySep.mem
                                                         @x13)
                                                        @x18))
                                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x19
                                                           (Tm_refine_89d739a6255a3071367f54fed071a88f
                                                            @x12
                                                            @x13))
                                                          ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                          (=
                                                           (PulseCore.IndirectionTheorySep.join
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x12)
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x13))
                                                           @x19)
                                                          ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                          (=
                                                           (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                            (PulseCore.IndirectionTheorySep.join
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x12)
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x13)))
                                                           (PulseCore.BaseHeapSig.join_mem
                                                            (U_succ (U_succ (U_succ U_zero)))
                                                            (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x12))
                                                            (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x13)))))
                                                         ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,23-47,33)
                                                         (or
                                                          label_8
                                                          ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(52,13-56,9)
                                                           (PulseCore.IndirectionTheorySep.disjoint
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x11)
                                                            (PulseCore.IndirectionTheorySep.join
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x12)
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x13))))))
                                                        :qid @query.37)))
                                                     :qid @query.36))))
                                                 :qid @query.35)))
                                              :qid @query.34)))
                                           :qid @query.33)))
                                        :qid @query.32)))))
                                   :qid @query.28)))
                                :qid @query.27)))
                             :qid @query.26)))
                          :qid @query.25))
                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                        (forall ((@x9 Term))
                         (! (implies
                           (HasType
                            @x9
                            (FStar.Ghost.erased
                             (U_succ (U_succ (U_succ (U_succ U_zero))))
                             PulseCore.IndirectionTheorySep.mem))
                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType
                                @x10
                                (FStar.Ghost.erased
                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                 PulseCore.IndirectionTheorySep.mem))
                               ;; def=PulseCore.IndirectionTheoryActions.fst(53,6-53,12); use=PulseCore.IndirectionTheoryActions.fst(53,6-53,12)
                               (=
                                @x8
                                (FStar.Pervasives.Native.Mktuple2
                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                 (FStar.Ghost.erased
                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                  PulseCore.IndirectionTheorySep.mem)
                                 (FStar.Ghost.erased
                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                  PulseCore.IndirectionTheorySep.mem)
                                 @x9
                                 @x10)))
                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                              (and
                               ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(54,67-54,69)
                               (or
                                label_9
                                ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(54,67-54,69)
                                (Valid
                                 ;; def=PulseCore.IndirectionTheorySep.fsti(123,52-123,73); use=PulseCore.IndirectionTheoryActions.fst(54,67-54,69)
                                 (ApplyTT
                                  (ApplyTT
                                   PulseCore.IndirectionTheorySep.interp@tok
                                   (PulseCore.IndirectionTheorySep.star @x1 @x2))
                                  (FStar.Ghost.reveal
                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                   PulseCore.IndirectionTheorySep.mem
                                   @x10))))
                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x11
                                    (FStar.Ghost.erased
                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                     PulseCore.IndirectionTheorySep.mem))
                                   ;; def=PulseCore.IndirectionTheorySep.fsti(123,37-123,38); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                   (= @x10 @x11))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x12
                                       (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x10 @x1 @x2))
                                      ;; def=PulseCore.IndirectionTheorySep.fsti(124,2-132,1); use=PulseCore.IndirectionTheoryActions.fst(54,50-54,70)
                                      (=
                                       (PulseCore.IndirectionTheorySep.split_mem @x1 @x2 @x10)
                                       @x12))
                                     ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (Tm_refine_326a11dd426d787fde91e51440f7e0c6 @x10 @x1 @x2))
                                         ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                         (=
                                          @x13
                                          (PulseCore.IndirectionTheorySep.split_mem @x1 @x2 @x10))
                                         ;; def=PulseCore.IndirectionTheoryActions.fst(52,2-56,9); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                         (=
                                          (PulseCore.IndirectionTheorySep.split_mem @x1 @x2 @x10)
                                          @x13))
                                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x14
                                             (FStar.Ghost.erased
                                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                                              (FStar.Pervasives.Native.tuple2
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               (FStar.Ghost.erased
                                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                PulseCore.IndirectionTheorySep.mem)
                                               (FStar.Ghost.erased
                                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                PulseCore.IndirectionTheorySep.mem))))
                                            ;; def=PulseCore.IndirectionTheoryActions.fst(54,6-54,70); use=PulseCore.IndirectionTheoryActions.fst(54,6-54,70)
                                            (=
                                             (FStar.Ghost.hide
                                              (U_succ (U_succ (U_succ (U_succ U_zero))))
                                              (FStar.Pervasives.Native.tuple2
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               (U_succ (U_succ (U_succ (U_succ U_zero))))
                                               (FStar.Ghost.erased
                                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                PulseCore.IndirectionTheorySep.mem)
                                               (FStar.Ghost.erased
                                                (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                PulseCore.IndirectionTheorySep.mem))
                                              (PulseCore.IndirectionTheorySep.split_mem @x1 @x2 @x10))
                                             @x14))
                                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (FStar.Pervasives.Native.tuple3
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)))
                                               ;; def=PulseCore.IndirectionTheoryActions.fst(55,6-55,18); use=PulseCore.IndirectionTheoryActions.fst(55,6-55,18)
                                               (=
                                                (FStar.Pervasives.Native.Mktuple3
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)
                                                 (FStar.Ghost.erased
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  PulseCore.IndirectionTheorySep.mem)
                                                 @x9
                                                 (FStar.Pervasives.Native.fst
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  (FStar.Ghost.erased
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem)
                                                  (FStar.Ghost.erased
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem)
                                                  (FStar.Ghost.reveal
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   (FStar.Pervasives.Native.tuple2
                                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                    (FStar.Ghost.erased
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     PulseCore.IndirectionTheorySep.mem)
                                                    (FStar.Ghost.erased
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     PulseCore.IndirectionTheorySep.mem))
                                                   @x14))
                                                 (FStar.Pervasives.Native.snd
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                  (FStar.Ghost.erased
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem)
                                                  (FStar.Ghost.erased
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   PulseCore.IndirectionTheorySep.mem)
                                                  (FStar.Ghost.reveal
                                                   (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                   (FStar.Pervasives.Native.tuple2
                                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                    (FStar.Ghost.erased
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     PulseCore.IndirectionTheorySep.mem)
                                                    (FStar.Ghost.erased
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     PulseCore.IndirectionTheorySep.mem))
                                                   @x14)))
                                                @x15))
                                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                              (and
                                               ;; def=PulseCore.IndirectionTheoryActions.fst(54,73-56,9); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                               (forall ((@x16 Term) (@x17 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x16
                                                    (FStar.Pervasives.Native.tuple3
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)))
                                                   (HasType
                                                    @x17
                                                    (FStar.Pervasives.Native.tuple3
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)
                                                     (FStar.Ghost.erased
                                                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                      PulseCore.IndirectionTheorySep.mem)))
                                                   ;; def=PulseCore.IndirectionTheoryActions.fst(42,2-43,15); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                   (= @x16 @x17))
                                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                  (forall ((@x18 Term))
                                                   (! (implies
                                                     (HasType
                                                      @x18
                                                      (FStar.Ghost.erased
                                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                       PulseCore.IndirectionTheorySep.mem))
                                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                     (forall ((@x19 Term))
                                                      (! (implies
                                                        (HasType
                                                         @x19
                                                         (FStar.Ghost.erased
                                                          (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                          PulseCore.IndirectionTheorySep.mem))
                                                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                        (forall ((@x20 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x20
                                                             (FStar.Ghost.erased
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem))
                                                            ;; def=PulseCore.IndirectionTheoryActions.fst(43,8-43,15); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                            (=
                                                             @x17
                                                             (FStar.Pervasives.Native.Mktuple3
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              (FStar.Ghost.erased
                                                               (U_succ
                                                                (U_succ (U_succ (U_succ U_zero))))
                                                               PulseCore.IndirectionTheorySep.mem)
                                                              (FStar.Ghost.erased
                                                               (U_succ
                                                                (U_succ (U_succ (U_succ U_zero))))
                                                               PulseCore.IndirectionTheorySep.mem)
                                                              (FStar.Ghost.erased
                                                               (U_succ
                                                                (U_succ (U_succ (U_succ U_zero))))
                                                               PulseCore.IndirectionTheorySep.mem)
                                                              @x18
                                                              @x19
                                                              @x20)))
                                                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                           (and
                                                            (implies
                                                             ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                             (Valid
                                                              ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                              (PulseCore.IndirectionTheorySep.disjoint
                                                               (FStar.Ghost.reveal
                                                                (U_succ
                                                                 (U_succ (U_succ (U_succ U_zero))))
                                                                PulseCore.IndirectionTheorySep.mem
                                                                @x19)
                                                               (FStar.Ghost.reveal
                                                                (U_succ
                                                                 (U_succ (U_succ (U_succ U_zero))))
                                                                PulseCore.IndirectionTheorySep.mem
                                                                @x20)))
                                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x21
                                                                  PulseCore.IndirectionTheorySep.mem)
                                                                 ;; def=PulseCore.IndirectionTheorySep.fsti(75,14-75,16); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                 (=
                                                                  (FStar.Ghost.reveal
                                                                   (U_succ
                                                                    (U_succ (U_succ (U_succ U_zero))))
                                                                   PulseCore.IndirectionTheorySep.mem
                                                                   @x18)
                                                                  @x21))
                                                                ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x22
                                                                     PulseCore.IndirectionTheorySep.mem)
                                                                    ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                    (=
                                                                     (FStar.Ghost.reveal
                                                                      (U_succ
                                                                       (U_succ
                                                                        (U_succ (U_succ U_zero))))
                                                                      PulseCore.IndirectionTheorySep.mem
                                                                      @x19)
                                                                     @x22))
                                                                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                   (forall ((@x23 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x23
                                                                        PulseCore.IndirectionTheorySep.mem)
                                                                       ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                       (=
                                                                        (FStar.Ghost.reveal
                                                                         (U_succ
                                                                          (U_succ
                                                                           (U_succ (U_succ U_zero))))
                                                                         PulseCore.IndirectionTheorySep.mem
                                                                         @x20)
                                                                        @x23))
                                                                      ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(46,23-46,24)
                                                                      (or
                                                                       label_10
                                                                       ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                       (Valid
                                                                        ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                        (PulseCore.IndirectionTheorySep.disjoint
                                                                         (FStar.Ghost.reveal
                                                                          (U_succ
                                                                           (U_succ
                                                                            (U_succ (U_succ U_zero))))
                                                                          PulseCore.IndirectionTheorySep.mem
                                                                          @x19)
                                                                         (FStar.Ghost.reveal
                                                                          (U_succ
                                                                           (U_succ
                                                                            (U_succ (U_succ U_zero))))
                                                                          PulseCore.IndirectionTheorySep.mem
                                                                          @x20)))))
                                                                     :qid @query.51)))
                                                                  :qid @query.50)))
                                                               :qid @query.49)))
                                                            (implies
                                                             ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                             (and
                                                              ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                              (Valid
                                                               ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                               (PulseCore.IndirectionTheorySep.disjoint
                                                                (FStar.Ghost.reveal
                                                                 (U_succ
                                                                  (U_succ (U_succ (U_succ U_zero))))
                                                                 PulseCore.IndirectionTheorySep.mem
                                                                 @x19)
                                                                (FStar.Ghost.reveal
                                                                 (U_succ
                                                                  (U_succ (U_succ (U_succ U_zero))))
                                                                 PulseCore.IndirectionTheorySep.mem
                                                                 @x20)))
                                                              ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                              (Valid
                                                               ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                               (PulseCore.IndirectionTheorySep.disjoint
                                                                (FStar.Ghost.reveal
                                                                 (U_succ
                                                                  (U_succ (U_succ (U_succ U_zero))))
                                                                 PulseCore.IndirectionTheorySep.mem
                                                                 @x18)
                                                                (PulseCore.IndirectionTheorySep.join
                                                                 (FStar.Ghost.reveal
                                                                  (U_succ
                                                                   (U_succ (U_succ (U_succ U_zero))))
                                                                  PulseCore.IndirectionTheorySep.mem
                                                                  @x19)
                                                                 (FStar.Ghost.reveal
                                                                  (U_succ
                                                                   (U_succ (U_succ (U_succ U_zero))))
                                                                  PulseCore.IndirectionTheorySep.mem
                                                                  @x20)))))
                                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x21
                                                                  PulseCore.IndirectionTheorySep.mem)
                                                                 ;; def=Prims.fst(160,41-160,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                 (=
                                                                  (FStar.Ghost.reveal
                                                                   (U_succ
                                                                    (U_succ (U_succ (U_succ U_zero))))
                                                                   PulseCore.IndirectionTheorySep.mem
                                                                   @x3)
                                                                  @x21))
                                                                ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x22
                                                                     PulseCore.IndirectionTheorySep.mem)
                                                                    ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                    (=
                                                                     (FStar.Ghost.reveal
                                                                      (U_succ
                                                                       (U_succ
                                                                        (U_succ (U_succ U_zero))))
                                                                      PulseCore.IndirectionTheorySep.mem
                                                                      @x18)
                                                                     @x22))
                                                                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                   (forall ((@x23 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x23
                                                                        PulseCore.IndirectionTheorySep.mem)
                                                                       ;; def=PulseCore.IndirectionTheorySep.fsti(79,10-79,12); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                       (=
                                                                        (FStar.Ghost.reveal
                                                                         (U_succ
                                                                          (U_succ
                                                                           (U_succ (U_succ U_zero))))
                                                                         PulseCore.IndirectionTheorySep.mem
                                                                         @x19)
                                                                        @x23))
                                                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                      (forall ((@x24 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType
                                                                           @x24
                                                                           PulseCore.IndirectionTheorySep.mem)
                                                                          ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                          (=
                                                                           (FStar.Ghost.reveal
                                                                            (U_succ
                                                                             (U_succ
                                                                              (U_succ
                                                                               (U_succ U_zero))))
                                                                            PulseCore.IndirectionTheorySep.mem
                                                                            @x20)
                                                                           @x24))
                                                                         ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                         (and
                                                                          ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,31-47,32)
                                                                          (or
                                                                           label_11
                                                                           ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                           (Valid
                                                                            ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                            (PulseCore.IndirectionTheorySep.disjoint
                                                                             (FStar.Ghost.reveal
                                                                              (U_succ
                                                                               (U_succ
                                                                                (U_succ
                                                                                 (U_succ U_zero))))
                                                                              PulseCore.IndirectionTheorySep.mem
                                                                              @x19)
                                                                             (FStar.Ghost.reveal
                                                                              (U_succ
                                                                               (U_succ
                                                                                (U_succ
                                                                                 (U_succ U_zero))))
                                                                              PulseCore.IndirectionTheorySep.mem
                                                                              @x20))))
                                                                          ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                          (forall ((@x25 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x25
                                                                               (Tm_refine_def6c8df220214828c37f1f447bfcd23
                                                                                @x19))
                                                                              ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                              (=
                                                                               @x25
                                                                               (FStar.Ghost.reveal
                                                                                (U_succ
                                                                                 (U_succ
                                                                                  (U_succ
                                                                                   (U_succ U_zero))))
                                                                                PulseCore.IndirectionTheorySep.mem
                                                                                @x20))
                                                                              ;; def=PulseCore.IndirectionTheorySep.fsti(79,19-79,21); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                              (=
                                                                               (FStar.Ghost.reveal
                                                                                (U_succ
                                                                                 (U_succ
                                                                                  (U_succ
                                                                                   (U_succ U_zero))))
                                                                                PulseCore.IndirectionTheorySep.mem
                                                                                @x20)
                                                                               @x25))
                                                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                             (forall ((@x26 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x26
                                                                                  (Tm_refine_89d739a6255a3071367f54fed071a88f
                                                                                   @x19
                                                                                   @x20))
                                                                                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,18-79,45); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                                 (=
                                                                                  (PulseCore.IndirectionTheorySep.join
                                                                                   (FStar.Ghost.reveal
                                                                                    (U_succ
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        U_zero))))
                                                                                    PulseCore.IndirectionTheorySep.mem
                                                                                    @x19)
                                                                                   (FStar.Ghost.reveal
                                                                                    (U_succ
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        U_zero))))
                                                                                    PulseCore.IndirectionTheorySep.mem
                                                                                    @x20))
                                                                                  @x26)
                                                                                 ;; def=PulseCore.IndirectionTheorySep.fsti(80,10-80,83); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                                 (=
                                                                                  (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                                                   (PulseCore.IndirectionTheorySep.join
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x19)
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x20)))
                                                                                  (PulseCore.BaseHeapSig.join_mem
                                                                                   (U_succ
                                                                                    (U_succ
                                                                                     (U_succ U_zero)))
                                                                                   (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x19))
                                                                                   (PulseCore.IndirectionTheorySep.timeless_mem_of
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x20)))))
                                                                                ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(47,23-47,33)
                                                                                (or
                                                                                 label_12
                                                                                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                                 (Valid
                                                                                  ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(54,73-56,9)
                                                                                  (PulseCore.IndirectionTheorySep.disjoint
                                                                                   (FStar.Ghost.reveal
                                                                                    (U_succ
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        U_zero))))
                                                                                    PulseCore.IndirectionTheorySep.mem
                                                                                    @x18)
                                                                                   (PulseCore.IndirectionTheorySep.join
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x19)
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_succ
                                                                                      (U_succ
                                                                                       (U_succ
                                                                                        (U_succ
                                                                                         U_zero))))
                                                                                     PulseCore.IndirectionTheorySep.mem
                                                                                     @x20))))))
                                                                               :qid @query.57)))
                                                                            :qid @query.56))))
                                                                        :qid @query.55)))
                                                                     :qid @query.54)))
                                                                  :qid @query.53)))
                                                               :qid @query.52)))))
                                                          :qid @query.48)))
                                                       :qid @query.47)))
                                                    :qid @query.46)))
                                                 :qid @query.45))
                                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (HasType
                                                   @x16
                                                   (FStar.Ghost.erased
                                                    (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                    PulseCore.IndirectionTheorySep.mem))
                                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                                  (forall ((@x17 Term))
                                                   (! (implies
                                                     (HasType
                                                      @x17
                                                      (FStar.Ghost.erased
                                                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                       PulseCore.IndirectionTheorySep.mem))
                                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheoryActions.fst(52,2-56,9)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x18
                                                          (FStar.Ghost.erased
                                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                           PulseCore.IndirectionTheorySep.mem))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(55,6-55,13); use=PulseCore.IndirectionTheoryActions.fst(55,6-55,13)
                                                         (=
                                                          @x15
                                                          (FStar.Pervasives.Native.Mktuple3
                                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                           (U_succ (U_succ (U_succ (U_succ U_zero))))
                                                           (FStar.Ghost.erased
                                                            (U_succ
                                                             (U_succ (U_succ (U_succ U_zero))))
                                                            PulseCore.IndirectionTheorySep.mem)
                                                           (FStar.Ghost.erased
                                                            (U_succ
                                                             (U_succ (U_succ (U_succ U_zero))))
                                                            PulseCore.IndirectionTheorySep.mem)
                                                           (FStar.Ghost.erased
                                                            (U_succ
                                                             (U_succ (U_succ (U_succ U_zero))))
                                                            PulseCore.IndirectionTheorySep.mem)
                                                           @x16
                                                           @x17
                                                           @x18)))
                                                        ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-50,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                        (and
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_13
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheoryActions.fst(45,4-45,16); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                           (PulseCore.IndirectionTheorySep.disjoint
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x17)
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x18))))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_14
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheoryActions.fst(46,4-46,25); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                           (PulseCore.IndirectionTheorySep.disjoint
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x16)
                                                            (PulseCore.IndirectionTheorySep.join
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x17)
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x18)))))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(47,4-47,33); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_15
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(47,4-47,33); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (=
                                                           (FStar.Ghost.reveal
                                                            (U_succ
                                                             (U_succ (U_succ (U_succ U_zero))))
                                                            PulseCore.IndirectionTheorySep.mem
                                                            @x3)
                                                           (PulseCore.IndirectionTheorySep.join
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x16)
                                                            (PulseCore.IndirectionTheorySep.join
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x17)
                                                             (FStar.Ghost.reveal
                                                              (U_succ
                                                               (U_succ (U_succ (U_succ U_zero))))
                                                              PulseCore.IndirectionTheorySep.mem
                                                              @x18)))))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(48,4-48,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_16
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(48,4-48,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheoryActions.fst(48,4-48,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             PulseCore.IndirectionTheorySep.interp@tok
                                                             @x0)
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x16))))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(49,4-49,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_17
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(49,4-49,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheoryActions.fst(49,4-49,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             PulseCore.IndirectionTheorySep.interp@tok
                                                             @x1)
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x17))))
                                                         ;; def=PulseCore.IndirectionTheoryActions.fst(50,4-50,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                         (or
                                                          label_18
                                                          ;; def=PulseCore.IndirectionTheoryActions.fst(50,4-50,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                          (Valid
                                                           ;; def=PulseCore.IndirectionTheoryActions.fst(50,4-50,15); use=PulseCore.IndirectionTheoryActions.fst(56,2-56,3)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             PulseCore.IndirectionTheorySep.interp@tok
                                                             @x2)
                                                            (FStar.Ghost.reveal
                                                             (U_succ
                                                              (U_succ (U_succ (U_succ U_zero))))
                                                             PulseCore.IndirectionTheorySep.mem
                                                             @x18))))))
                                                       :qid @query.60)))
                                                    :qid @query.59)))
                                                 :qid @query.58))))
                                             :qid @query.44)))
                                          :qid @query.43)))
                                       :qid @query.42)))
                                    :qid @query.41)))
                                 :qid @query.40))))
                             :qid @query.39)))
                          :qid @query.38))))
                      :qid @query.24)))
                   :qid @query.23)))
                :qid @query.22))))
            :qid @query.15)))
         :qid @query.14))))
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

; QUERY ID: (PulseCore.IndirectionTheoryActions.split_mem3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.clear_except_hogs (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.credits (Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.join_mem (Term Term) Term)
(declare-fun PulseCore.IndirectionTheorySep.update_timeless_mem (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_a254442bf25a6acae475a188228f6b43 (Term Term) Term)
(declare-fun Tm_refine_ccadda238d94cb73304ec1155cf405fd (Term Term) Term)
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
; Equation for PulseCore.IndirectionTheorySep.join_mem
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,4-94,12); use=PulseCore.IndirectionTheorySep.fsti(94,4-94,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheorySep.join_mem @x0 @x1)
     (PulseCore.IndirectionTheorySep.join @x0 @x1))
    :pattern ((PulseCore.IndirectionTheorySep.join_mem @x0 @x1))
    :qid equation_PulseCore.IndirectionTheorySep.join_mem))
  :named equation_PulseCore.IndirectionTheorySep.join_mem))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_a254442bf25a6acae475a188228f6b43
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheorySep.fsti(94,52-94,77)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_a254442bf25a6acae475a188228f6b43 @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_a254442bf25a6acae475a188228f6b43 @x0 @x1))))
    :qid haseqTm_refine_a254442bf25a6acae475a188228f6b43))
  :named haseqTm_refine_a254442bf25a6acae475a188228f6b43))
; haseq for Tm_refine_ccadda238d94cb73304ec1155cf405fd
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.update_timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheorySep.fsti(33,2-33,116)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x0 @x1))))
    :qid haseqTm_refine_ccadda238d94cb73304ec1155cf405fd))
  :named haseqTm_refine_ccadda238d94cb73304ec1155cf405fd))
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
; Lemma: PulseCore.IndirectionTheorySep.update_timeless_mem_id
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.update_timeless_mem_id; Namespace PulseCore.IndirectionTheorySep
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     ;; def=PulseCore.IndirectionTheorySep.fsti(102,8-102,56); use=PulseCore.IndirectionTheorySep.fsti(102,8-102,56)
     (=
      (PulseCore.IndirectionTheorySep.update_timeless_mem
       @x0
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x0))
      @x0))
    :pattern
     ((PulseCore.IndirectionTheorySep.update_timeless_mem
       @x0
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x0)))
    :qid lemma_PulseCore.IndirectionTheorySep.update_timeless_mem_id))
  :named lemma_PulseCore.IndirectionTheorySep.update_timeless_mem_id))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheorySep.fsti(94,52-94,77)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a254442bf25a6acae475a188228f6b43 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheorySep.fsti(94,60-94,75)
      (= @x1 (PulseCore.IndirectionTheorySep.join @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a254442bf25a6acae475a188228f6b43 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a254442bf25a6acae475a188228f6b43))
  :named refinement_interpretation_Tm_refine_a254442bf25a6acae475a188228f6b43))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.update_timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheorySep.fsti(33,2-33,116)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheorySep.fsti(33,10-33,32)
      (= (PulseCore.IndirectionTheorySep.timeless_mem_of @x1) @x2)
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheorySep.fsti(33,36-33,54)
      (= (PulseCore.IndirectionTheorySep.level @x3) (PulseCore.IndirectionTheorySep.level @x1))
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheorySep.fsti(33,58-33,80)
      (= (PulseCore.IndirectionTheorySep.credits @x3) (PulseCore.IndirectionTheorySep.credits @x1))
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheorySep.fsti(33,84-33,114)
      (=
       (PulseCore.IndirectionTheorySep.current_loc @x3)
       (PulseCore.IndirectionTheorySep.current_loc @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ccadda238d94cb73304ec1155cf405fd))
  :named refinement_interpretation_Tm_refine_ccadda238d94cb73304ec1155cf405fd))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheorySep.fsti(94,52-94,77)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_a254442bf25a6acae475a188228f6b43 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_a254442bf25a6acae475a188228f6b43 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_a254442bf25a6acae475a188228f6b43))
  :named refinement_kinding_Tm_refine_a254442bf25a6acae475a188228f6b43))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.update_timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheorySep.fsti(33,2-33,116)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_ccadda238d94cb73304ec1155cf405fd))
  :named refinement_kinding_Tm_refine_ccadda238d94cb73304ec1155cf405fd))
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
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.clear_except_hogs; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(81,4-81,21); use=PulseCore.IndirectionTheorySep.fsti(81,4-81,21)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType
      (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
      PulseCore.IndirectionTheorySep.mem))
    :pattern ((PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
    :qid typing_PulseCore.IndirectionTheorySep.clear_except_hogs))
  :named typing_PulseCore.IndirectionTheorySep.clear_except_hogs))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.credits; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(29,4-29,11); use=PulseCore.IndirectionTheorySep.fsti(29,4-29,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.IndirectionTheorySep.mem)
     (HasType (PulseCore.IndirectionTheorySep.credits @x0) Prims.nat))
    :pattern ((PulseCore.IndirectionTheorySep.credits @x0))
    :qid typing_PulseCore.IndirectionTheorySep.credits))
  :named typing_PulseCore.IndirectionTheorySep.credits))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.join_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,4-94,12); use=PulseCore.IndirectionTheorySep.fsti(94,4-94,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 (Tm_refine_9d7f3b20e568196355a7831f26eaf1a1 @x0)))
     (HasType
      (PulseCore.IndirectionTheorySep.join_mem @x0 @x1)
      (Tm_refine_a254442bf25a6acae475a188228f6b43 @x0 @x1)))
    :pattern ((PulseCore.IndirectionTheorySep.join_mem @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.join_mem))
  :named typing_PulseCore.IndirectionTheorySep.join_mem))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheorySep.update_timeless_mem; Namespace PulseCore.IndirectionTheorySep
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(32,4-32,23); use=PulseCore.IndirectionTheorySep.fsti(32,4-32,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.IndirectionTheorySep.mem)
      (HasType @x1 PulseCore.IndirectionTheorySep.timeless_mem))
     (HasType
      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
      (Tm_refine_ccadda238d94cb73304ec1155cf405fd @x1 @x0)))
    :pattern ((PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1))
    :qid typing_PulseCore.IndirectionTheorySep.update_timeless_mem))
  :named typing_PulseCore.IndirectionTheorySep.update_timeless_mem))
(push) ;; push{1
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
(declare-fun Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_054fcaf37bc6e60b4180184d6e5b6737))
  :named refinement_kinding_Tm_refine_054fcaf37bc6e60b4180184d6e5b6737))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (=
       (PulseCore.IndirectionTheorySep.timeless_mem_of @x1)
       (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x2 @x3))
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (= (PulseCore.IndirectionTheorySep.level @x4) (PulseCore.IndirectionTheorySep.level @x1))
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (= (PulseCore.IndirectionTheorySep.credits @x4) (PulseCore.IndirectionTheorySep.credits @x1))
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (=
       (PulseCore.IndirectionTheorySep.current_loc @x4)
       (PulseCore.IndirectionTheorySep.current_loc @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_054fcaf37bc6e60b4180184d6e5b6737))
  :named refinement_interpretation_Tm_refine_054fcaf37bc6e60b4180184d6e5b6737))
; haseq for Tm_refine_054fcaf37bc6e60b4180184d6e5b6737
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-33,116); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x0 @x1 @x2))))
    :qid haseqTm_refine_054fcaf37bc6e60b4180184d6e5b6737))
  :named haseqTm_refine_054fcaf37bc6e60b4180184d6e5b6737))
(declare-fun Tm_refine_7b607f0ea48e562467764b5c7b601eb7 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_7b607f0ea48e562467764b5c7b601eb7))
  :named refinement_kinding_Tm_refine_7b607f0ea48e562467764b5c7b601eb7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (or
       ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
       (and
        ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
        (=
         (PulseCore.IndirectionTheorySep.timeless_mem_of @x1)
         (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x2 @x3))
        ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
        (= (PulseCore.IndirectionTheorySep.level @x4) (PulseCore.IndirectionTheorySep.level @x1))
        ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
        (= (PulseCore.IndirectionTheorySep.credits @x4) (PulseCore.IndirectionTheorySep.credits @x1))
        ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
        (=
         (PulseCore.IndirectionTheorySep.current_loc @x4)
         (PulseCore.IndirectionTheorySep.current_loc @x1)))
       ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
       (=
        @x1
        (PulseCore.IndirectionTheorySep.join
         (PulseCore.IndirectionTheorySep.update_timeless_mem @x4 @x2)
         (PulseCore.IndirectionTheorySep.update_timeless_mem
          (PulseCore.IndirectionTheorySep.clear_except_hogs @x4)
          @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b607f0ea48e562467764b5c7b601eb7))
  :named refinement_interpretation_Tm_refine_7b607f0ea48e562467764b5c7b601eb7))
; haseq for Tm_refine_7b607f0ea48e562467764b5c7b601eb7
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x0 @x1 @x2))))
    :qid haseqTm_refine_7b607f0ea48e562467764b5c7b601eb7))
  :named haseqTm_refine_7b607f0ea48e562467764b5c7b601eb7))
(declare-fun Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,22-94,49); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
  :named refinement_kinding_Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,22-94,49); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(94,32-94,46); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (Valid
       ;; def=PulseCore.IndirectionTheorySep.fsti(94,32-94,46); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
       (PulseCore.IndirectionTheorySep.disjoint
        (PulseCore.IndirectionTheorySep.update_timeless_mem @x2 @x3)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
  :named refinement_interpretation_Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
; haseq for Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,22-94,49); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x0 @x1))))
    :qid haseqTm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
  :named haseqTm_refine_1ab638f43c19cc6d551f4e4b21b2c16b))
(declare-fun Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_e11faa2e49453b7996c7ae6ed265fb04))
  :named refinement_kinding_Tm_refine_e11faa2e49453b7996c7ae6ed265fb04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.IndirectionTheorySep.mem)
      ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
      (=
       @x1
       (PulseCore.IndirectionTheorySep.join
        (PulseCore.IndirectionTheorySep.update_timeless_mem @x2 @x3)
        (PulseCore.IndirectionTheorySep.update_timeless_mem
         (PulseCore.IndirectionTheorySep.clear_except_hogs @x2)
         @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_e11faa2e49453b7996c7ae6ed265fb04))
  :named refinement_interpretation_Tm_refine_e11faa2e49453b7996c7ae6ed265fb04))
; haseq for Tm_refine_e11faa2e49453b7996c7ae6ed265fb04
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheorySep.fsti(94,52-94,77); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.IndirectionTheorySep.mem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x0 @x1 @x2))))
    :qid haseqTm_refine_e11faa2e49453b7996c7ae6ed265fb04))
  :named haseqTm_refine_e11faa2e49453b7996c7ae6ed265fb04))

; Encoding query formula : forall (m: PulseCore.IndirectionTheorySep.mem)
;   (p1: PulseCore.IndirectionTheorySep.timeless_mem)
;   (p2: PulseCore.IndirectionTheorySep.timeless_mem).
;   (forall (_: Prims.squash (PulseCore.BaseHeapSig.disjoint_mem p1 p2)).
;       (* - Could not prove post-condition *)
;       PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem m
;             p1)
;         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                 m)
;             p2) ==>
;       (forall (n: PulseCore.IndirectionTheorySep.mem).
;           PulseCore.BaseHeapSig.disjoint_mem p1 p2 /\
;           (~(PulseCore.IndirectionTheorySep.timeless_mem_of n ==
;               PulseCore.BaseHeapSig.join_mem p1 p2 /\
;               PulseCore.IndirectionTheorySep.level m == PulseCore.IndirectionTheorySep.level n /\
;               PulseCore.IndirectionTheorySep.credits m == PulseCore.IndirectionTheorySep.credits n /\
;               PulseCore.IndirectionTheorySep.current_loc m ==
;               PulseCore.IndirectionTheorySep.current_loc n) ==>
;             PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.update_timeless_mem
;                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                   p2) ==
;             p2 /\
;             PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.clear_except_hogs m
;               ) ==
;             PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.update_timeless_mem
;                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                   p2) /\
;             PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.clear_except_hogs
;                   m) ==
;             PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.update_timeless_mem
;                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                   p2) /\
;             PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.clear_except_hogs
;                   m) ==
;             PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.update_timeless_mem
;                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                   p2) ==>
;             PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem
;                   m
;                   p1)
;               (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                       m)
;                   p2))) /\
;       (forall (any_result: Type).
;           n:
;           PulseCore.IndirectionTheorySep.mem
;             { PulseCore.IndirectionTheorySep.timeless_mem_of n ==
;               PulseCore.BaseHeapSig.join_mem p1 p2 /\
;               PulseCore.IndirectionTheorySep.level m == PulseCore.IndirectionTheorySep.level n /\
;               PulseCore.IndirectionTheorySep.credits m == PulseCore.IndirectionTheorySep.credits n /\
;               PulseCore.IndirectionTheorySep.current_loc m ==
;               PulseCore.IndirectionTheorySep.current_loc n \/
;               n ==
;               PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                     m
;                     p1)
;                 (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                         m)
;                     p2) } ==
;           any_result ==>
;           PulseCore.BaseHeapSig.disjoint_mem p1 p2 /\
;           (forall (any_result: PulseCore.IndirectionTheorySep.timeless_mem).
;               p2 == any_result ==>
;               (forall (any_result: PulseCore.BaseHeapSig.mem).
;                   PulseCore.BaseHeapSig.join_mem p1 p2 == any_result ==>
;                   (forall (any_result:
;                       n:
;                       PulseCore.IndirectionTheorySep.mem
;                         { PulseCore.IndirectionTheorySep.timeless_mem_of n ==
;                           PulseCore.BaseHeapSig.join_mem p1 p2 /\
;                           PulseCore.IndirectionTheorySep.level m ==
;                           PulseCore.IndirectionTheorySep.level n /\
;                           PulseCore.IndirectionTheorySep.credits m ==
;                           PulseCore.IndirectionTheorySep.credits n /\
;                           PulseCore.IndirectionTheorySep.current_loc m ==
;                           PulseCore.IndirectionTheorySep.current_loc n }).
;                       PulseCore.IndirectionTheorySep.update_timeless_mem m
;                         (PulseCore.BaseHeapSig.join_mem p1 p2) ==
;                       any_result ==>
;                       (PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) ==
;                         PulseCore.BaseHeapSig.join_mem p1 p2 /\
;                         PulseCore.IndirectionTheorySep.level m ==
;                         PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) /\
;                         PulseCore.IndirectionTheorySep.credits m ==
;                         PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) /\
;                         PulseCore.IndirectionTheorySep.current_loc m ==
;                         PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) ==>
;                         PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) ==
;                         PulseCore.BaseHeapSig.join_mem p1 p2 /\
;                         PulseCore.IndirectionTheorySep.level m ==
;                         PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) /\
;                         PulseCore.IndirectionTheorySep.credits m ==
;                         PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) /\
;                         PulseCore.IndirectionTheorySep.current_loc m ==
;                         PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               (PulseCore.BaseHeapSig.join_mem p1 p2)) \/
;                         PulseCore.IndirectionTheorySep.update_timeless_mem m
;                           (PulseCore.BaseHeapSig.join_mem p1 p2) ==
;                         PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                               m
;                               p1)
;                           (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                   m)
;                               p2)) /\
;                       (forall (return_val:
;                           n:
;                           PulseCore.IndirectionTheorySep.mem
;                             { PulseCore.IndirectionTheorySep.timeless_mem_of n ==
;                               PulseCore.BaseHeapSig.join_mem p1 p2 /\
;                               PulseCore.IndirectionTheorySep.level m ==
;                               PulseCore.IndirectionTheorySep.level n /\
;                               PulseCore.IndirectionTheorySep.credits m ==
;                               PulseCore.IndirectionTheorySep.credits n /\
;                               PulseCore.IndirectionTheorySep.current_loc m ==
;                               PulseCore.IndirectionTheorySep.current_loc n \/
;                               n ==
;                               PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                     m
;                                     p1)
;                                 (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                         m)
;                                     p2) }).
;                           return_val ==
;                           PulseCore.IndirectionTheorySep.update_timeless_mem m
;                             (PulseCore.BaseHeapSig.join_mem p1 p2) ==>
;                           PulseCore.IndirectionTheorySep.update_timeless_mem m
;                             (PulseCore.BaseHeapSig.join_mem p1 p2) ==
;                           return_val ==>
;                           (PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                                   p2) ==
;                             p2 /\
;                             PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                   m) ==
;                             PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                                   p2) /\
;                             PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                   m) ==
;                             PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                                   p2) /\
;                             PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                   m) ==
;                             PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                   (PulseCore.IndirectionTheorySep.clear_except_hogs m)
;                                   p2) ==>
;                             PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                   m
;                                   p1)
;                               (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                       m)
;                                   p2)) /\
;                           (forall (return_val:
;                               m1:
;                               PulseCore.IndirectionTheorySep.mem
;                                 { PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     m1 }).
;                               return_val ==
;                               PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                     m)
;                                 p2 ==>
;                               (forall (any_result:
;                                   m:
;                                   PulseCore.IndirectionTheorySep.mem
;                                     { m ==
;                                       PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                             m
;                                             p1)
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                                 m)
;                                             p2) }).
;                                   PulseCore.IndirectionTheorySep.join_mem (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                             m)
;                                         p2) ==
;                                   any_result ==>
;                                   PulseCore.IndirectionTheorySep.join_mem (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                             m)
;                                         p2) ==
;                                   PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                             m)
;                                         p2) ==>
;                                   PulseCore.IndirectionTheorySep.timeless_mem_of (PulseCore.IndirectionTheorySep.join_mem
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem m p1)
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                                 m)
;                                             p2)) ==
;                                   PulseCore.BaseHeapSig.join_mem p1 p2 /\
;                                   PulseCore.IndirectionTheorySep.level m ==
;                                   PulseCore.IndirectionTheorySep.level (PulseCore.IndirectionTheorySep.join_mem
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem m p1)
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                                 m)
;                                             p2)) /\
;                                   PulseCore.IndirectionTheorySep.credits m ==
;                                   PulseCore.IndirectionTheorySep.credits (PulseCore.IndirectionTheorySep.join_mem
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem m p1)
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                                 m)
;                                             p2)) /\
;                                   PulseCore.IndirectionTheorySep.current_loc m ==
;                                   PulseCore.IndirectionTheorySep.current_loc (PulseCore.IndirectionTheorySep.join_mem
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem m p1)
;                                         (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                                 m)
;                                             p2)) \/
;                                   PulseCore.IndirectionTheorySep.join_mem (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                             m)
;                                         p2) ==
;                                   PulseCore.IndirectionTheorySep.join (PulseCore.IndirectionTheorySep.update_timeless_mem
;                                         m
;                                         p1)
;                                     (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                                             m)
;                                         p2))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       PulseCore.BaseHeapSig.disjoint_mem p1 p2 /\
;       (forall (pure_result: Prims.unit).
;           PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem
;                 m
;                 p1)
;             (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                     m)
;                 p2) /\
;           PulseCore.IndirectionTheorySep.update_timeless_mem m
;             (PulseCore.BaseHeapSig.join_mem p1 p2) ==
;           PulseCore.IndirectionTheorySep.join_mem (PulseCore.IndirectionTheorySep.update_timeless_mem
;                 m
;                 p1)
;             (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                     m)
;                 p2) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           PulseCore.IndirectionTheorySep.disjoint m
;             (PulseCore.IndirectionTheorySep.clear_except_hogs m) /\
;           PulseCore.IndirectionTheorySep.join m (PulseCore.IndirectionTheorySep.clear_except_hogs m) ==
;           m ==>
;           PulseCore.IndirectionTheorySep.disjoint m
;             (PulseCore.IndirectionTheorySep.clear_except_hogs m) /\
;           PulseCore.BaseHeapSig.disjoint_mem p1 p2 /\
;           (forall (pure_result: Prims.unit).
;               PulseCore.IndirectionTheorySep.disjoint (PulseCore.IndirectionTheorySep.update_timeless_mem
;                     m
;                     p1)
;                 (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                         m)
;                     p2) /\
;               PulseCore.IndirectionTheorySep.join_mem (PulseCore.IndirectionTheorySep.update_timeless_mem
;                     m
;                     p1)
;                 (PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.clear_except_hogs
;                         m)
;                     p2) ==
;               PulseCore.IndirectionTheorySep.update_timeless_mem (PulseCore.IndirectionTheorySep.join_mem
;                     m
;                     (PulseCore.IndirectionTheorySep.clear_except_hogs m))
;                 (PulseCore.BaseHeapSig.join_mem p1 p2) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let update_timeless_mem_join’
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
       (HasType @x0 PulseCore.IndirectionTheorySep.mem)
       (HasType @x1 PulseCore.IndirectionTheorySep.timeless_mem)
       (HasType @x2 PulseCore.IndirectionTheorySep.timeless_mem))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.IndirectionTheoryActions.fst(64,2-65,56); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType
            @x3
            (Prims.squash
             (PulseCore.BaseHeapSig.disjoint_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2)))
           ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-61,88); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
           (Valid
            ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-61,88); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
            (PulseCore.IndirectionTheorySep.disjoint
             (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
             (PulseCore.IndirectionTheorySep.update_timeless_mem
              (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
              @x2))))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
          (and
           ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-63,90); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 PulseCore.IndirectionTheorySep.mem)
              ;; def=PulseCore.IndirectionTheoryActions.fst(58,42-63,90); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
              (and
               ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(62,43-62,45)
               (or
                label_1
                ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                (Valid
                 ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (PulseCore.BaseHeapSig.disjoint_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2)))
               (implies
                (and
                 ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (not
                  ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                  (and
                   ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                   (=
                    (PulseCore.IndirectionTheorySep.timeless_mem_of @x4)
                    (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2))
                   ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                   (=
                    (PulseCore.IndirectionTheorySep.level @x0)
                    (PulseCore.IndirectionTheorySep.level @x4))
                   ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                   (=
                    (PulseCore.IndirectionTheorySep.credits @x0)
                    (PulseCore.IndirectionTheorySep.credits @x4))
                   ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                   (=
                    (PulseCore.IndirectionTheorySep.current_loc @x0)
                    (PulseCore.IndirectionTheorySep.current_loc @x4))))
                 ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (=
                  (PulseCore.IndirectionTheorySep.timeless_mem_of
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                    @x2))
                  @x2)
                 ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (=
                  (PulseCore.IndirectionTheorySep.level
                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                  (PulseCore.IndirectionTheorySep.level
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                    @x2)))
                 ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (=
                  (PulseCore.IndirectionTheorySep.credits
                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                  (PulseCore.IndirectionTheorySep.credits
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                    @x2)))
                 ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (=
                  (PulseCore.IndirectionTheorySep.current_loc
                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                  (PulseCore.IndirectionTheorySep.current_loc
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                    @x2))))
                ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(63,8-63,16)
                (or
                 label_2
                 ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (Valid
                  ;; def=PulseCore.IndirectionTheorySep.fsti(79,28-79,42); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                  (PulseCore.IndirectionTheorySep.disjoint
                   (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                    @x2)))))))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
               ;; def=Prims.fst(160,31-160,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (= (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x1 @x2 @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
              (and
               ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(62,43-62,45)
               (or
                label_3
                ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                (Valid
                 ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (PulseCore.BaseHeapSig.disjoint_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2)))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 PulseCore.IndirectionTheorySep.timeless_mem)
                   ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                   (= @x2 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ U_zero)))))
                      ;; def=PulseCore.IndirectionTheorySep.fsti(32,34-32,35); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                      (=
                       (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2)
                       @x6))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Tm_refine_054fcaf37bc6e60b4180184d6e5b6737 @x1 @x2 @x0))
                         ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                         (=
                          (PulseCore.IndirectionTheorySep.update_timeless_mem
                           @x0
                           (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2))
                          @x7))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                        (and
                         (implies
                          ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                          (and
                           ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (=
                            (PulseCore.IndirectionTheorySep.timeless_mem_of
                             (PulseCore.IndirectionTheorySep.update_timeless_mem
                              @x0
                              (PulseCore.BaseHeapSig.join_mem
                               (U_succ (U_succ (U_succ U_zero)))
                               @x1
                               @x2)))
                            (PulseCore.BaseHeapSig.join_mem
                             (U_succ (U_succ (U_succ U_zero)))
                             @x1
                             @x2))
                           ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (=
                            (PulseCore.IndirectionTheorySep.level @x0)
                            (PulseCore.IndirectionTheorySep.level
                             (PulseCore.IndirectionTheorySep.update_timeless_mem
                              @x0
                              (PulseCore.BaseHeapSig.join_mem
                               (U_succ (U_succ (U_succ U_zero)))
                               @x1
                               @x2))))
                           ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (=
                            (PulseCore.IndirectionTheorySep.credits @x0)
                            (PulseCore.IndirectionTheorySep.credits
                             (PulseCore.IndirectionTheorySep.update_timeless_mem
                              @x0
                              (PulseCore.BaseHeapSig.join_mem
                               (U_succ (U_succ (U_succ U_zero)))
                               @x1
                               @x2))))
                           ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (=
                            (PulseCore.IndirectionTheorySep.current_loc @x0)
                            (PulseCore.IndirectionTheorySep.current_loc
                             (PulseCore.IndirectionTheorySep.update_timeless_mem
                              @x0
                              (PulseCore.BaseHeapSig.join_mem
                               (U_succ (U_succ (U_succ U_zero)))
                               @x1
                               @x2)))))
                          ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-94,75); use=PulseCore.IndirectionTheoryActions.fst(62,6-62,46)
                          (or
                           label_4
                           ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (and
                            ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                            (=
                             (PulseCore.IndirectionTheorySep.timeless_mem_of
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2)))
                             (PulseCore.BaseHeapSig.join_mem
                              (U_succ (U_succ (U_succ U_zero)))
                              @x1
                              @x2))
                            ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                            (=
                             (PulseCore.IndirectionTheorySep.level @x0)
                             (PulseCore.IndirectionTheorySep.level
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2))))
                            ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                            (=
                             (PulseCore.IndirectionTheorySep.credits @x0)
                             (PulseCore.IndirectionTheorySep.credits
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2))))
                            ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                            (=
                             (PulseCore.IndirectionTheorySep.current_loc @x0)
                             (PulseCore.IndirectionTheorySep.current_loc
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2)))))
                           ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                           (=
                            (PulseCore.IndirectionTheorySep.update_timeless_mem
                             @x0
                             (PulseCore.BaseHeapSig.join_mem
                              (U_succ (U_succ (U_succ U_zero)))
                              @x1
                              @x2))
                            (PulseCore.IndirectionTheorySep.join
                             (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                             (PulseCore.IndirectionTheorySep.update_timeless_mem
                              (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                              @x2)))))
                         ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (Tm_refine_7b607f0ea48e562467764b5c7b601eb7 @x1 @x2 @x0))
                             ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                             (=
                              @x8
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2)))
                             ;; def=Prims.fst(160,41-160,42); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                             (=
                              (PulseCore.IndirectionTheorySep.update_timeless_mem
                               @x0
                               (PulseCore.BaseHeapSig.join_mem
                                (U_succ (U_succ (U_succ U_zero)))
                                @x1
                                @x2))
                              @x8))
                            ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                            (and
                             (implies
                              ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                              (and
                               ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                               (=
                                (PulseCore.IndirectionTheorySep.timeless_mem_of
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                                  (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                  @x2))
                                @x2)
                               ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                               (=
                                (PulseCore.IndirectionTheorySep.level
                                 (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                                (PulseCore.IndirectionTheorySep.level
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                                  (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                  @x2)))
                               ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                               (=
                                (PulseCore.IndirectionTheorySep.credits
                                 (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                                (PulseCore.IndirectionTheorySep.credits
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                                  (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                  @x2)))
                               ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                               (=
                                (PulseCore.IndirectionTheorySep.current_loc
                                 (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                                (PulseCore.IndirectionTheorySep.current_loc
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                                  (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                  @x2))))
                              ;; def=PulseCore.IndirectionTheorySep.fsti(94,32-94,46); use=PulseCore.IndirectionTheoryActions.fst(63,44-63,90)
                              (or
                               label_5
                               ;; def=PulseCore.IndirectionTheorySep.fsti(94,32-94,46); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                               (Valid
                                ;; def=PulseCore.IndirectionTheorySep.fsti(94,32-94,46); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                (PulseCore.IndirectionTheorySep.disjoint
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                                  (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                  @x2)))))
                             ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 (Tm_refine_1ab638f43c19cc6d551f4e4b21b2c16b @x0 @x1))
                                 ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                 (=
                                  @x9
                                  (PulseCore.IndirectionTheorySep.update_timeless_mem
                                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                   @x2)))
                                ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (Tm_refine_e11faa2e49453b7996c7ae6ed265fb04 @x0 @x1 @x2))
                                    ;; def=PulseCore.IndirectionTheorySep.fsti(33,2-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                    (=
                                     (PulseCore.IndirectionTheorySep.join_mem
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem
                                       (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                       @x2))
                                     @x10)
                                    ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                    (=
                                     (PulseCore.IndirectionTheorySep.join_mem
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem
                                       (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                       @x2))
                                     (PulseCore.IndirectionTheorySep.join
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem
                                       (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                       @x2))))
                                   ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-94,75); use=PulseCore.IndirectionTheoryActions.fst(63,8-63,90)
                                   (or
                                    label_6
                                    ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                    (and
                                     ;; def=PulseCore.IndirectionTheorySep.fsti(33,10-33,32); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                     (=
                                      (PulseCore.IndirectionTheorySep.timeless_mem_of
                                       (PulseCore.IndirectionTheorySep.join_mem
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem
                                         (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                         @x2)))
                                      (PulseCore.BaseHeapSig.join_mem
                                       (U_succ (U_succ (U_succ U_zero)))
                                       @x1
                                       @x2))
                                     ;; def=PulseCore.IndirectionTheorySep.fsti(33,36-33,54); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                     (=
                                      (PulseCore.IndirectionTheorySep.level @x0)
                                      (PulseCore.IndirectionTheorySep.level
                                       (PulseCore.IndirectionTheorySep.join_mem
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem
                                         (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                         @x2))))
                                     ;; def=PulseCore.IndirectionTheorySep.fsti(33,58-33,80); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                     (=
                                      (PulseCore.IndirectionTheorySep.credits @x0)
                                      (PulseCore.IndirectionTheorySep.credits
                                       (PulseCore.IndirectionTheorySep.join_mem
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem
                                         (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                         @x2))))
                                     ;; def=PulseCore.IndirectionTheorySep.fsti(33,84-33,114); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                     (=
                                      (PulseCore.IndirectionTheorySep.current_loc @x0)
                                      (PulseCore.IndirectionTheorySep.current_loc
                                       (PulseCore.IndirectionTheorySep.join_mem
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                        (PulseCore.IndirectionTheorySep.update_timeless_mem
                                         (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                         @x2)))))
                                    ;; def=PulseCore.IndirectionTheorySep.fsti(94,60-94,75); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                                    (=
                                     (PulseCore.IndirectionTheorySep.join_mem
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem
                                       (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                       @x2))
                                     (PulseCore.IndirectionTheorySep.join
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                                      (PulseCore.IndirectionTheorySep.update_timeless_mem
                                       (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                                       @x2)))))
                                  :qid @query.9)))
                               :qid @query.8))))
                           :qid @query.7))))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4))))
             :qid @query.3))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=PulseCore.IndirectionTheoryActions.fst(59,18-59,38); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
           (Valid
            ;; def=PulseCore.IndirectionTheoryActions.fst(59,18-59,38); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
            (PulseCore.BaseHeapSig.disjoint_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_7 (HasType @x4 Prims.unit))
               ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-61,88); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (or
                label_8
                ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-61,88); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                (Valid
                 ;; def=PulseCore.IndirectionTheoryActions.fst(61,6-61,88); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                 (PulseCore.IndirectionTheorySep.disjoint
                  (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                  (PulseCore.IndirectionTheorySep.update_timeless_mem
                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                   @x2))))
               ;; def=PulseCore.IndirectionTheoryActions.fst(62,6-63,90); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (or
                label_9
                ;; def=PulseCore.IndirectionTheoryActions.fst(62,6-63,90); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                (=
                 (PulseCore.IndirectionTheorySep.update_timeless_mem
                  @x0
                  (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2))
                 (PulseCore.IndirectionTheorySep.join_mem
                  (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                  (PulseCore.IndirectionTheorySep.update_timeless_mem
                   (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                   @x2)))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(64,2-65,56)
                (ApplyTT @x3 @x4)))
             :qid @query.11)))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(64,2-64,11)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=PulseCore.IndirectionTheorySep.fsti(83,9-83,41); use=PulseCore.IndirectionTheoryActions.fst(64,2-64,11)
              (Valid
               ;; def=PulseCore.IndirectionTheorySep.fsti(83,9-83,41); use=PulseCore.IndirectionTheoryActions.fst(64,2-64,11)
               (PulseCore.IndirectionTheorySep.disjoint
                @x0
                (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)))
              ;; def=PulseCore.IndirectionTheorySep.fsti(83,45-83,78); use=PulseCore.IndirectionTheoryActions.fst(64,2-64,11)
              (=
               (PulseCore.IndirectionTheorySep.join
                @x0
                (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
               @x0))
             ;; def=Prims.fst(409,29-409,97); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
             (and
              ;; def=PulseCore.IndirectionTheorySep.fsti(106,18-106,32); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
              (or
               label_10
               ;; def=PulseCore.IndirectionTheorySep.fsti(106,18-106,32); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
               (Valid
                ;; def=PulseCore.IndirectionTheorySep.fsti(106,18-106,32); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                (PulseCore.IndirectionTheorySep.disjoint
                 @x0
                 (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))))
              ;; def=PulseCore.IndirectionTheorySep.fsti(106,36-106,56); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
              (or
               label_11
               ;; def=PulseCore.IndirectionTheorySep.fsti(106,36-106,56); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
               (Valid
                ;; def=PulseCore.IndirectionTheorySep.fsti(106,36-106,56); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                (PulseCore.BaseHeapSig.disjoint_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2)))
              ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  ;; def=PulseCore.IndirectionTheorySep.fsti(107,13-107,77); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                  (Valid
                   ;; def=PulseCore.IndirectionTheorySep.fsti(107,13-107,77); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                   (PulseCore.IndirectionTheorySep.disjoint
                    (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                    (PulseCore.IndirectionTheorySep.update_timeless_mem
                     (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                     @x2)))
                  ;; def=PulseCore.IndirectionTheorySep.fsti(108,6-109,63); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                  (=
                   (PulseCore.IndirectionTheorySep.join_mem
                    (PulseCore.IndirectionTheorySep.update_timeless_mem @x0 @x1)
                    (PulseCore.IndirectionTheorySep.update_timeless_mem
                     (PulseCore.IndirectionTheorySep.clear_except_hogs @x0)
                     @x2))
                   (PulseCore.IndirectionTheorySep.update_timeless_mem
                    (PulseCore.IndirectionTheorySep.join_mem
                     @x0
                     (PulseCore.IndirectionTheorySep.clear_except_hogs @x0))
                    (PulseCore.BaseHeapSig.join_mem (U_succ (U_succ (U_succ U_zero))) @x1 @x2))))
                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=PulseCore.IndirectionTheoryActions.fst(65,2-65,26)
                  (ApplyTT @x3 @x5)))
                :qid @query.13))))
            :qid @query.12)))
         :qid @query.10))))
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

; QUERY ID: (PulseCore.IndirectionTheoryActions.update_timeless_mem_join, 1)
; STATUS: unsat
