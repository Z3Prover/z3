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

(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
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
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.BaseHeapSig.affine_mem_prop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.disjoint_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.interp (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.interp@tok (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.is_affine_mem_prop (Universe Term) Term)
(declare-fun PulseCore.BaseHeapSig.join_mem (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.slprop (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.star (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
(declare-fun PulseCore.Heap2.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.interp@tok (Universe) Term)
(declare-fun PulseCore.Heap2.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap2.slprop (Universe) Term)
(declare-fun PulseCore.Heap2.star (Universe Term Term) Term)
(declare-fun Tm_abs_424a81319c7add5a56d8108662cd6db7 (Universe Term Term) Term)
(declare-fun Tm_abs_bc6a9e18bf8bfba160db60e74bc25b33 (Universe Term) Term)
; p: slprop -> m: heap -> Prims.prop
(declare-fun Tm_arrow_43b27d1261a2c54468015690eac449c6 (Universe) Term)
; p: slprop -> affine_mem_prop
(declare-fun Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de (Universe) Term)
; _: mem -> prop
(declare-fun Tm_arrow_d7596da2852b346f595f5c8f942306cb (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_08e393b54235e81c11e2c51ca6ea3f12 (Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 (Universe Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_db111823925798cc41b170fcbced0960))
  :named @kick_partial_app_db111823925798cc41b170fcbced0960))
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
; Equation for PulseCore.BaseHeapSig.interp
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(5,4-5,10); use=PulseCore.BaseHeapSig.fst(5,4-5,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.Heap2.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.interp))
  :named equation_PulseCore.BaseHeapSig.interp))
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
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.mem))
  :named function_token_typing_PulseCore.BaseHeapSig.mem))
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
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid function_token_typing_PulseCore.Heap2.heap))
  :named function_token_typing_PulseCore.Heap2.heap))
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
     (Valid (Prims.hasEq (U_succ (U_unif 0)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 0)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 0)) (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1))))
    :qid haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named haseqTm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; haseq for Tm_refine_6f7ed314c16302398e68803a14017f08
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1))))
    :qid haseqTm_refine_6f7ed314c16302398e68803a14017f08))
  :named haseqTm_refine_6f7ed314c16302398e68803a14017f08))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de
;;; Fact-ids: Name PulseCore.BaseHeapSig.interp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(43,14-43,47); use=PulseCore.BaseHeapSig.fsti(43,14-43,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
  :named kinding_Tm_arrow_bed50e488c196c5ce7021f84dcc5a0de))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
      ;; def=Prims.fst(632,63-632,76); use=Prims.fst(632,63-632,76)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 @x3)
         ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
         (Valid
          ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
          (ApplyTT @x1 @x4)))
        :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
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
   (! (HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 0))))
    :pattern
     ((HasType (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1) (Tm_type (U_succ (U_unif 0)))))
    :qid refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
  :named refinement_kinding_Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.IndefiniteDescription.indefinite_description_ghost; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,4-29,32); use=FStar.IndefiniteDescription.fsti(29,4-29,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (HasType
      (FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2)
      (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x2 @x1)))
    :pattern ((FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2))
    :qid typing_FStar.IndefiniteDescription.indefinite_description_ghost))
  :named typing_FStar.IndefiniteDescription.indefinite_description_ghost))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid typing_PulseCore.BaseHeapSig.mem))
  :named typing_PulseCore.BaseHeapSig.mem))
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
(declare-fun uu___620 () Universe)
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
    :qid @kick_partial_app_57bd3c2dd93d342eb5d2ee7b294307fd))
  :named @kick_partial_app_57bd3c2dd93d342eb5d2ee7b294307fd))
(declare-fun Tm_refine_02d3621d1719de992e05d2d339d90e5c (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(42,38-42,79); use=PulseCore.BaseHeapSig.fst(42,38-42,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_unif 335))))
    :pattern
     ((HasType
       (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_unif 335)))))
    :qid refinement_kinding_Tm_refine_02d3621d1719de992e05d2d339d90e5c))
  :named refinement_kinding_Tm_refine_02d3621d1719de992e05d2d339d90e5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(42,38-42,79); use=PulseCore.BaseHeapSig.fst(42,38-42,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(42,48-42,76)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(42,48-42,76)
       (ApplyTT
        (ApplyTT
         (PulseCore.BaseHeapSig.interp@tok @u2)
         (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.star @u2 @x4 @x5)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_02d3621d1719de992e05d2d339d90e5c))
  :named refinement_interpretation_Tm_refine_02d3621d1719de992e05d2d339d90e5c))
; haseq for Tm_refine_02d3621d1719de992e05d2d339d90e5c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(42,38-42,79); use=PulseCore.BaseHeapSig.fst(42,38-42,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 335))
       (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_unif 335)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_unif 335))
        (Tm_refine_02d3621d1719de992e05d2d339d90e5c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_02d3621d1719de992e05d2d339d90e5c))
  :named haseqTm_refine_02d3621d1719de992e05d2d339d90e5c))




(declare-fun Tm_refine_67af81dc347fbbb826c7e0adf209bede (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_67af81dc347fbbb826c7e0adf209bede))
  :named refinement_kinding_Tm_refine_67af81dc347fbbb826c7e0adf209bede))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u2))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (exists ((@x3 Term))
       (! (and
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT @x1 @x3)))
        :qid refinement_interpretation_Tm_refine_67af81dc347fbbb826c7e0adf209bede.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u2)))
    :qid refinement_interpretation_Tm_refine_67af81dc347fbbb826c7e0adf209bede))
  :named refinement_interpretation_Tm_refine_67af81dc347fbbb826c7e0adf209bede))
; haseq for Tm_refine_67af81dc347fbbb826c7e0adf209bede
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_67af81dc347fbbb826c7e0adf209bede @u0))))
    :qid haseqTm_refine_67af81dc347fbbb826c7e0adf209bede))
  :named haseqTm_refine_67af81dc347fbbb826c7e0adf209bede))



(declare-fun Tm_refine_3c2b98accccc5c0147fbd3256122c532 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_unif 349))))
    :pattern
     ((HasType
       (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_unif 349)))))
    :qid refinement_kinding_Tm_refine_3c2b98accccc5c0147fbd3256122c532))
  :named refinement_kinding_Tm_refine_3c2b98accccc5c0147fbd3256122c532))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (exists ((@x7 Term))
       (! (and
         (HasType @x7 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x1))
         ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (PulseCore.BaseHeapSig.disjoint_mem @u2 @x1 @x7))
         ;; def=PulseCore.BaseHeapSig.fst(46,27-46,47); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (= @x3 (PulseCore.BaseHeapSig.join_mem @u2 @x1 @x7))
         ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x1))
         ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT
           (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x5 @x6))
           @x7)))
        :qid refinement_interpretation_Tm_refine_3c2b98accccc5c0147fbd3256122c532.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3c2b98accccc5c0147fbd3256122c532))
  :named refinement_interpretation_Tm_refine_3c2b98accccc5c0147fbd3256122c532))
; haseq for Tm_refine_3c2b98accccc5c0147fbd3256122c532
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 349))
       (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_succ (U_unif 349)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_unif 349))
        (Tm_refine_3c2b98accccc5c0147fbd3256122c532 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3c2b98accccc5c0147fbd3256122c532))
  :named haseqTm_refine_3c2b98accccc5c0147fbd3256122c532))








; _: m1: mem{disjoint_mem return_val m1} -> prop
(declare-fun Tm_arrow_6e1d38b3f22ae035651dba13437e98ea (Universe Term) Term)
; kinding_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u0 @x1) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))
  :named kinding_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u2 @x3)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))
; interpretation_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u1 @x2))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u1 @x2)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_6e1d38b3f22ae035651dba13437e98ea))

(declare-fun Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d))
  :named refinement_kinding_Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u2 @x3))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x3))
         ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT @x1 @x4)))
        :qid refinement_interpretation_Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d))
  :named refinement_interpretation_Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d))
; haseq for Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d @u0 @x1))))
    :qid haseqTm_refine_d6aa7cfa3dd6374906489feb54abdb1d))
  :named haseqTm_refine_d6aa7cfa3dd6374906489feb54abdb1d))


(declare-fun Tm_refine_58a968e343818aee6a11c7eac8f9413d (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_type (U_succ (U_unif 379))))
    :pattern
     ((HasType
       (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u0 @x1 @x2 @x3 @x4 @x5)
       (Tm_type (U_succ (U_unif 379)))))
    :qid refinement_kinding_Tm_refine_58a968e343818aee6a11c7eac8f9413d))
  :named refinement_kinding_Tm_refine_58a968e343818aee6a11c7eac8f9413d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(48,4-48,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(48,4-48,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(48,27-48,47); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (= @x4 (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(48,51-48,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(48,51-48,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x3))
      ;; def=PulseCore.BaseHeapSig.fst(48,66-48,87); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(48,66-48,87); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (ApplyTT
        (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.star @u2 @x6 @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_58a968e343818aee6a11c7eac8f9413d))
  :named refinement_interpretation_Tm_refine_58a968e343818aee6a11c7eac8f9413d))
; haseq for Tm_refine_58a968e343818aee6a11c7eac8f9413d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 379))
       (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_succ (U_unif 379)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_unif 379))
        (Tm_refine_58a968e343818aee6a11c7eac8f9413d @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_58a968e343818aee6a11c7eac8f9413d))
  :named haseqTm_refine_58a968e343818aee6a11c7eac8f9413d))











(declare-fun Tm_refine_edf53c065c2930c1504ca4ccc04da271 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u0 @x1 @x2 @x3)
     (Tm_type (U_succ (U_unif 402))))
    :pattern
     ((HasType
       (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u0 @x1 @x2 @x3)
       (Tm_type (U_succ (U_unif 402)))))
    :qid refinement_kinding_Tm_refine_edf53c065c2930c1504ca4ccc04da271))
  :named refinement_kinding_Tm_refine_edf53c065c2930c1504ca4ccc04da271))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (exists ((@x6 Term))
       (! (and
         (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u2 @x1))
         ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (PulseCore.BaseHeapSig.disjoint_mem @u2 @x1 @x6))
         ;; def=PulseCore.BaseHeapSig.fst(51,26-51,47); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (= @x3 (PulseCore.BaseHeapSig.join_mem @u2 @x1 @x6))
         ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x4) @x1))
         ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x6)))
        :qid refinement_interpretation_Tm_refine_edf53c065c2930c1504ca4ccc04da271.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_edf53c065c2930c1504ca4ccc04da271))
  :named refinement_interpretation_Tm_refine_edf53c065c2930c1504ca4ccc04da271))
; haseq for Tm_refine_edf53c065c2930c1504ca4ccc04da271
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 402))
       (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq (U_succ (U_unif 402)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_unif 402))
        (Tm_refine_edf53c065c2930c1504ca4ccc04da271 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_edf53c065c2930c1504ca4ccc04da271))
  :named haseqTm_refine_edf53c065c2930c1504ca4ccc04da271))













(declare-fun Tm_refine_1c52b1410972da7ae984dca06d81b0ee (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_unif 429))))
    :pattern
     ((HasType
       (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_unif 429)))))
    :qid refinement_kinding_Tm_refine_1c52b1410972da7ae984dca06d81b0ee))
  :named refinement_kinding_Tm_refine_1c52b1410972da7ae984dca06d81b0ee))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(53,4-53,22); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(53,4-53,22); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (PulseCore.BaseHeapSig.disjoint_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(53,26-53,47); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (= @x4 (PulseCore.BaseHeapSig.join_mem @u2 @x3 @x1))
      ;; def=PulseCore.BaseHeapSig.fst(53,51-53,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(53,51-53,62); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x5) @x3))
      ;; def=PulseCore.BaseHeapSig.fst(53,66-53,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(53,66-53,77); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x6) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1c52b1410972da7ae984dca06d81b0ee))
  :named refinement_interpretation_Tm_refine_1c52b1410972da7ae984dca06d81b0ee))
; haseq for Tm_refine_1c52b1410972da7ae984dca06d81b0ee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_unif 429))
       (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_succ (U_unif 429)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_unif 429))
        (Tm_refine_1c52b1410972da7ae984dca06d81b0ee @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1c52b1410972da7ae984dca06d81b0ee))
  :named haseqTm_refine_1c52b1410972da7ae984dca06d81b0ee))

























(declare-fun Tm_abs_5760a6ba71de100048b0678c115c0868 (Universe Term Term Term Term) Term)
; typing_Tm_abs_5760a6ba71de100048b0678c115c0868
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(53,4-53,77); use=PulseCore.BaseHeapSig.fst(53,4-53,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_5760a6ba71de100048b0678c115c0868 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u0 @x1))
    :pattern ((Tm_abs_5760a6ba71de100048b0678c115c0868 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_5760a6ba71de100048b0678c115c0868))
  :named typing_Tm_abs_5760a6ba71de100048b0678c115c0868))
; interpretation_Tm_abs_5760a6ba71de100048b0678c115c0868
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(53,4-53,77); use=PulseCore.BaseHeapSig.fst(53,4-53,77)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_5760a6ba71de100048b0678c115c0868 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (PulseCore.BaseHeapSig.disjoint_mem @u1 @x2 @x0)
        (Prims.eq2
         (U_succ @u1)
         (PulseCore.BaseHeapSig.mem @u1)
         @x3
         (PulseCore.BaseHeapSig.join_mem @u1 @x2 @x0)))
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) @x4) @x2))
      (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) @x5) @x0)))
    :pattern ((ApplyTT (Tm_abs_5760a6ba71de100048b0678c115c0868 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_5760a6ba71de100048b0678c115c0868))
  :named interpretation_Tm_abs_5760a6ba71de100048b0678c115c0868))






























; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       (U_succ @u0)
       (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)
       (Tm_abs_5760a6ba71de100048b0678c115c0868 @u0 @x1 @x2 @x3 @x4)))
     ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1))
        ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(51,4-51,22)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(51,4-51,22)
         (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x5))
        ;; def=PulseCore.BaseHeapSig.fst(51,26-51,47); use=PulseCore.BaseHeapSig.fst(51,26-51,47)
        (= @x2 (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x5))
        ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(51,51-51,62)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(51,51-51,62)
         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x3) @x1))
        ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(51,66-51,77)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(51,66-51,77)
         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x4) @x5)))
       :qid l_quant_interp_ed28631111bf889762052ca78587971e.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        (U_succ @u0)
        (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)
        (Tm_abs_5760a6ba71de100048b0678c115c0868 @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_ed28631111bf889762052ca78587971e))
  :named l_quant_interp_ed28631111bf889762052ca78587971e))

(declare-fun Tm_abs_d32d418527120cb7a86c502b346cf0a1 (Universe Term Term Term) Term)
; typing_Tm_abs_d32d418527120cb7a86c502b346cf0a1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d32d418527120cb7a86c502b346cf0a1 @u0 @x1 @x2 @x3)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_d32d418527120cb7a86c502b346cf0a1 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_d32d418527120cb7a86c502b346cf0a1))
  :named typing_Tm_abs_d32d418527120cb7a86c502b346cf0a1))
; interpretation_Tm_abs_d32d418527120cb7a86c502b346cf0a1
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d32d418527120cb7a86c502b346cf0a1 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u1 @x0)
      (Tm_abs_5760a6ba71de100048b0678c115c0868 @u1 @x0 @x2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_d32d418527120cb7a86c502b346cf0a1 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d32d418527120cb7a86c502b346cf0a1))
  :named interpretation_Tm_abs_d32d418527120cb7a86c502b346cf0a1))

















































(declare-fun Tm_abs_328d47536c27eb86931ae09571c69c1d (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_328d47536c27eb86931ae09571c69c1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(48,4-48,87); use=PulseCore.BaseHeapSig.fst(48,4-48,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_328d47536c27eb86931ae09571c69c1d @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_6e1d38b3f22ae035651dba13437e98ea @u0 @x1))
    :pattern ((Tm_abs_328d47536c27eb86931ae09571c69c1d @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_328d47536c27eb86931ae09571c69c1d))
  :named typing_Tm_abs_328d47536c27eb86931ae09571c69c1d))
; interpretation_Tm_abs_328d47536c27eb86931ae09571c69c1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(48,4-48,87); use=PulseCore.BaseHeapSig.fst(48,4-48,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_328d47536c27eb86931ae09571c69c1d @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (PulseCore.BaseHeapSig.disjoint_mem @u1 @x2 @x0)
        (Prims.eq2
         (U_succ @u1)
         (PulseCore.BaseHeapSig.mem @u1)
         @x3
         (PulseCore.BaseHeapSig.join_mem @u1 @x2 @x0)))
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) @x4) @x2))
      (ApplyTT
       (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) (PulseCore.BaseHeapSig.star @u1 @x5 @x6))
       @x0)))
    :pattern ((ApplyTT (Tm_abs_328d47536c27eb86931ae09571c69c1d @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_328d47536c27eb86931ae09571c69c1d))
  :named interpretation_Tm_abs_328d47536c27eb86931ae09571c69c1d))






























; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       (U_succ @u0)
       (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)
       (Tm_abs_328d47536c27eb86931ae09571c69c1d @u0 @x1 @x2 @x3 @x4 @x5)))
     ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1))
        ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(46,4-46,23)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(46,4-46,23)
         (PulseCore.BaseHeapSig.disjoint_mem @u0 @x1 @x6))
        ;; def=PulseCore.BaseHeapSig.fst(46,27-46,47); use=PulseCore.BaseHeapSig.fst(46,27-46,47)
        (= @x2 (PulseCore.BaseHeapSig.join_mem @u0 @x1 @x6))
        ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(46,51-46,62)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(46,51-46,62)
         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x3) @x1))
        ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(46,66-46,87)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(46,66-46,87)
         (ApplyTT
          (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) (PulseCore.BaseHeapSig.star @u0 @x4 @x5))
          @x6)))
       :qid l_quant_interp_8458ea6c7bef3ae55ace863f5cbeb4bc.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        (U_succ @u0)
        (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u0 @x1)
        (Tm_abs_328d47536c27eb86931ae09571c69c1d @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_8458ea6c7bef3ae55ace863f5cbeb4bc))
  :named l_quant_interp_8458ea6c7bef3ae55ace863f5cbeb4bc))

(declare-fun Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 (Universe Term Term Term Term) Term)
; typing_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784))
  :named typing_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784))
; interpretation_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 @u1 @x0)
      (Tm_abs_328d47536c27eb86931ae09571c69c1d @u1 @x0 @x2 @x3 @x4 @x5)))
    :pattern ((ApplyTT (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784))
  :named interpretation_Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784))











































; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop)
;   (q: PulseCore.BaseHeapSig.slprop)
;   (r: PulseCore.BaseHeapSig.slprop)
;   (m:
;   PulseCore.BaseHeapSig.mem
;     {PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p (PulseCore.BaseHeapSig.star q r)) m})
; .
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p (PulseCore.BaseHeapSig.star q r)) m <==>
;       (exists (m0: PulseCore.BaseHeapSig.mem)
;           (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;           PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\ m == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;           PulseCore.BaseHeapSig.interp p m0 /\
;           PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m1)) ==>
;     (exists (x: PulseCore.BaseHeapSig.mem)
;         (m23: m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1}).
;         PulseCore.BaseHeapSig.disjoint_mem x m23 /\ m == PulseCore.BaseHeapSig.join_mem x m23 /\
;         PulseCore.BaseHeapSig.interp p x /\
;         PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) /\
;     (forall (any_result:
;         p: (_: PulseCore.BaseHeapSig.mem -> Prims.prop){exists (x: PulseCore.BaseHeapSig.mem). p x})
;       .
;         (fun m1 ->
;             exists (m23: m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m1 m1}).
;               PulseCore.BaseHeapSig.disjoint_mem m1 m23 /\
;               m == PulseCore.BaseHeapSig.join_mem m1 m23 /\ PulseCore.BaseHeapSig.interp p m1 /\
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;         any_result ==>
;         (forall (any_result:
;             x:
;             PulseCore.BaseHeapSig.mem
;               { exists (m23: m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1})
;                 .
;                   PulseCore.BaseHeapSig.disjoint_mem x m23 /\
;                   m == PulseCore.BaseHeapSig.join_mem x m23 /\ PulseCore.BaseHeapSig.interp p x /\
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23 }).
;             FStar.IndefiniteDescription.indefinite_description_ghost PulseCore.BaseHeapSig.mem
;               (fun m1 ->
;                   exists (m23:
;                     m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m1 m1}).
;                     PulseCore.BaseHeapSig.disjoint_mem m1 m23 /\
;                     m == PulseCore.BaseHeapSig.join_mem m1 m23 /\ PulseCore.BaseHeapSig.interp p m1 /\
;                     PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;             any_result ==>
;             (forall (return_val:
;                 x:
;                 PulseCore.BaseHeapSig.mem
;                   { exists (m23:
;                       m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                       PulseCore.BaseHeapSig.disjoint_mem x m23 /\
;                       m == PulseCore.BaseHeapSig.join_mem x m23 /\ PulseCore.BaseHeapSig.interp p x /\
;                       PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23 }).
;                 return_val ==
;                 FStar.IndefiniteDescription.indefinite_description_ghost PulseCore.BaseHeapSig.mem
;                   (fun m1 ->
;                       exists (m23:
;                         m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m1 m1}).
;                         PulseCore.BaseHeapSig.disjoint_mem m1 m23 /\
;                         m == PulseCore.BaseHeapSig.join_mem m1 m23 /\
;                         PulseCore.BaseHeapSig.interp p m1 /\
;                         PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==>
;                 FStar.IndefiniteDescription.indefinite_description_ghost PulseCore.BaseHeapSig.mem
;                   (fun m1 ->
;                       exists (m23:
;                         m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m1 m1}).
;                         PulseCore.BaseHeapSig.disjoint_mem m1 m23 /\
;                         m == PulseCore.BaseHeapSig.join_mem m1 m23 /\
;                         PulseCore.BaseHeapSig.interp p m1 /\
;                         PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;                 return_val ==>
;                 (exists (x:
;                     m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                   .
;                     PulseCore.BaseHeapSig.disjoint_mem return_val x /\
;                     m == PulseCore.BaseHeapSig.join_mem return_val x /\
;                     PulseCore.BaseHeapSig.interp p return_val /\
;                     PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) x) /\
;                 (forall (any_result:
;                     p:
;                     (
;                           _:
;                             m1:
;                             PulseCore.BaseHeapSig.mem
;                               {PulseCore.BaseHeapSig.disjoint_mem return_val m1}
;                         -> Prims.prop)
;                       { exists (x:
;                           m1:
;                           PulseCore.BaseHeapSig.mem
;                             {PulseCore.BaseHeapSig.disjoint_mem return_val m1}).
;                           p x }).
;                     (fun m23 ->
;                         PulseCore.BaseHeapSig.disjoint_mem return_val m23 /\
;                         m == PulseCore.BaseHeapSig.join_mem return_val m23 /\
;                         PulseCore.BaseHeapSig.interp p return_val /\
;                         PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;                     any_result ==>
;                     (forall (any_result:
;                         x:
;                         (m1:
;                           PulseCore.BaseHeapSig.mem
;                             {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                           { PulseCore.BaseHeapSig.disjoint_mem return_val x /\
;                             m == PulseCore.BaseHeapSig.join_mem return_val x /\
;                             PulseCore.BaseHeapSig.interp p return_val /\
;                             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) x }).
;                         FStar.IndefiniteDescription.indefinite_description_ghost (m1:
;                             PulseCore.BaseHeapSig.mem
;                               {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                           (fun m23 ->
;                               PulseCore.BaseHeapSig.disjoint_mem return_val m23 /\
;                               m == PulseCore.BaseHeapSig.join_mem return_val m23 /\
;                               PulseCore.BaseHeapSig.interp p return_val /\
;                               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;                         any_result ==>
;                         (forall (return_val:
;                             x:
;                             (m1:
;                               PulseCore.BaseHeapSig.mem
;                                 {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                               { PulseCore.BaseHeapSig.disjoint_mem return_val x /\
;                                 m == PulseCore.BaseHeapSig.join_mem return_val x /\
;                                 PulseCore.BaseHeapSig.interp p return_val /\
;                                 PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) x }).
;                             return_val ==
;                             FStar.IndefiniteDescription.indefinite_description_ghost (m1:
;                                 PulseCore.BaseHeapSig.mem
;                                   {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                               (fun m23 ->
;                                   PulseCore.BaseHeapSig.disjoint_mem return_val m23 /\
;                                   m == PulseCore.BaseHeapSig.join_mem return_val m23 /\
;                                   PulseCore.BaseHeapSig.interp p return_val /\
;                                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==>
;                             FStar.IndefiniteDescription.indefinite_description_ghost (m1:
;                                 PulseCore.BaseHeapSig.mem
;                                   {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                               (fun m23 ->
;                                   PulseCore.BaseHeapSig.disjoint_mem return_val m23 /\
;                                   m == PulseCore.BaseHeapSig.join_mem return_val m23 /\
;                                   PulseCore.BaseHeapSig.interp p return_val /\
;                                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r) m23) ==
;                             return_val ==>
;                             (forall (pure_result: Prims.unit).
;                                 (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star q r)
;                                     return_val <==>
;                                   (exists (m0: PulseCore.BaseHeapSig.mem)
;                                       (m1:
;                                       PulseCore.BaseHeapSig.mem
;                                         {PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                                       PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                                       return_val == PulseCore.BaseHeapSig.join_mem m0 m1 /\
;                                       PulseCore.BaseHeapSig.interp q m0 /\
;                                       PulseCore.BaseHeapSig.interp r m1)) ==>
;                                 (exists (x: PulseCore.BaseHeapSig.mem)
;                                     (m3:
;                                     m1:
;                                     PulseCore.BaseHeapSig.mem
;                                       {PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                                     PulseCore.BaseHeapSig.disjoint_mem x m3 /\
;                                     return_val == PulseCore.BaseHeapSig.join_mem x m3 /\
;                                     PulseCore.BaseHeapSig.interp q x /\
;                                     PulseCore.BaseHeapSig.interp r m3) /\
;                                 (forall (any_result:
;                                     p:
;                                     (_: PulseCore.BaseHeapSig.mem -> Prims.prop)
;                                       {exists (x: PulseCore.BaseHeapSig.mem). p x}).
;                                     (fun m2 ->
;                                         exists (m3:
;                                           m1:
;                                           PulseCore.BaseHeapSig.mem
;                                             {PulseCore.BaseHeapSig.disjoint_mem m2 m1}).
;                                           PulseCore.BaseHeapSig.disjoint_mem m2 m3 /\
;                                           return_val == PulseCore.BaseHeapSig.join_mem m2 m3 /\
;                                           PulseCore.BaseHeapSig.interp q m2 /\
;                                           PulseCore.BaseHeapSig.interp r m3) ==
;                                     any_result ==>
;                                     (forall (any_result:
;                                         x:
;                                         PulseCore.BaseHeapSig.mem
;                                           { exists (m3:
;                                               m1:
;                                               PulseCore.BaseHeapSig.mem
;                                                 {PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                                               PulseCore.BaseHeapSig.disjoint_mem x m3 /\
;                                               return_val == PulseCore.BaseHeapSig.join_mem x m3 /\
;                                               PulseCore.BaseHeapSig.interp q x /\
;                                               PulseCore.BaseHeapSig.interp r m3 }).
;                                         FStar.IndefiniteDescription.indefinite_description_ghost PulseCore.BaseHeapSig.mem
;                                           (fun m2 ->
;                                               exists (m3:
;                                                 m1:
;                                                 PulseCore.BaseHeapSig.mem
;                                                   {PulseCore.BaseHeapSig.disjoint_mem m2 m1}).
;                                                 PulseCore.BaseHeapSig.disjoint_mem m2 m3 /\
;                                                 return_val == PulseCore.BaseHeapSig.join_mem m2 m3 /\
;                                                 PulseCore.BaseHeapSig.interp q m2 /\
;                                                 PulseCore.BaseHeapSig.interp r m3) ==
;                                         any_result ==>
;                                         (forall (return_val:
;                                             x:
;                                             PulseCore.BaseHeapSig.mem
;                                               { exists (m3:
;                                                   m1:
;                                                   PulseCore.BaseHeapSig.mem
;                                                     {PulseCore.BaseHeapSig.disjoint_mem x m1}).
;                                                   PulseCore.BaseHeapSig.disjoint_mem x m3 /\
;                                                   return_val == PulseCore.BaseHeapSig.join_mem x m3 /\
;                                                   PulseCore.BaseHeapSig.interp q x /\
;                                                   PulseCore.BaseHeapSig.interp r m3 }).
;                                             return_val ==
;                                             FStar.IndefiniteDescription.indefinite_description_ghost
;                                               PulseCore.BaseHeapSig.mem
;                                               (fun m2 ->
;                                                   exists (m3:
;                                                     m1:
;                                                     PulseCore.BaseHeapSig.mem
;                                                       {PulseCore.BaseHeapSig.disjoint_mem m2 m1}).
;                                                     PulseCore.BaseHeapSig.disjoint_mem m2 m3 /\
;                                                     return_val ==
;                                                     PulseCore.BaseHeapSig.join_mem m2 m3 /\
;                                                     PulseCore.BaseHeapSig.interp q m2 /\
;                                                     PulseCore.BaseHeapSig.interp r m3) ==>
;                                             FStar.IndefiniteDescription.indefinite_description_ghost
;                                               PulseCore.BaseHeapSig.mem
;                                               (fun m2 ->
;                                                   exists (m3:
;                                                     m1:
;                                                     PulseCore.BaseHeapSig.mem
;                                                       {PulseCore.BaseHeapSig.disjoint_mem m2 m1}).
;                                                     PulseCore.BaseHeapSig.disjoint_mem m2 m3 /\
;                                                     return_val ==
;                                                     PulseCore.BaseHeapSig.join_mem m2 m3 /\
;                                                     PulseCore.BaseHeapSig.interp q m2 /\
;                                                     PulseCore.BaseHeapSig.interp r m3) ==
;                                             return_val ==>
;                                             (exists (x:
;                                                 m1:
;                                                 PulseCore.BaseHeapSig.mem
;                                                   {PulseCore.BaseHeapSig.disjoint_mem return_val m1})
;                                               .
;                                                 PulseCore.BaseHeapSig.disjoint_mem return_val x /\
;                                                 return_val ==
;                                                 PulseCore.BaseHeapSig.join_mem return_val x /\
;                                                 PulseCore.BaseHeapSig.interp q return_val /\
;                                                 PulseCore.BaseHeapSig.interp r x) /\
;                                             (forall (any_result:
;                                                 p:
;                                                 (
;                                                       _:
;                                                         m1:
;                                                         PulseCore.BaseHeapSig.mem
;                                                           { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                               m1 }
;                                                     -> Prims.prop)
;                                                   { exists (x:
;                                                       m1:
;                                                       PulseCore.BaseHeapSig.mem
;                                                         { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                             m1 }).
;                                                       p x }).
;                                                 (fun m3 ->
;                                                     PulseCore.BaseHeapSig.disjoint_mem return_val m3 /\
;                                                     return_val ==
;                                                     PulseCore.BaseHeapSig.join_mem return_val m3 /\
;                                                     PulseCore.BaseHeapSig.interp q return_val /\
;                                                     PulseCore.BaseHeapSig.interp r m3) ==
;                                                 any_result ==>
;                                                 (forall (any_result:
;                                                     x:
;                                                     (m1:
;                                                       PulseCore.BaseHeapSig.mem
;                                                         { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                             m1 })
;                                                       { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                           x /\
;                                                         return_val ==
;                                                         PulseCore.BaseHeapSig.join_mem return_val x /\
;                                                         PulseCore.BaseHeapSig.interp q return_val /\
;                                                         PulseCore.BaseHeapSig.interp r x }).
;                                                     FStar.IndefiniteDescription.indefinite_description_ghost
;                                                       (m1:
;                                                         PulseCore.BaseHeapSig.mem
;                                                           { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                               m1 })
;                                                       (fun m3 ->
;                                                           PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                             m3 /\
;                                                           return_val ==
;                                                           PulseCore.BaseHeapSig.join_mem return_val
;                                                             m3 /\
;                                                           PulseCore.BaseHeapSig.interp q return_val /\
;                                                           PulseCore.BaseHeapSig.interp r m3) ==
;                                                     any_result ==>
;                                                     (forall (return_val:
;                                                         x:
;                                                         (m1:
;                                                           PulseCore.BaseHeapSig.mem
;                                                             { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                 m1 })
;                                                           { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                               x /\
;                                                             return_val ==
;                                                             PulseCore.BaseHeapSig.join_mem return_val
;                                                               x /\
;                                                             PulseCore.BaseHeapSig.interp q
;                                                               return_val /\
;                                                             PulseCore.BaseHeapSig.interp r x }).
;                                                         return_val ==
;                                                         FStar.IndefiniteDescription.indefinite_description_ghost
;                                                           (m1:
;                                                             PulseCore.BaseHeapSig.mem
;                                                               { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                   m1 })
;                                                           (fun m3 ->
;                                                               PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                 m3 /\
;                                                               return_val ==
;                                                               PulseCore.BaseHeapSig.join_mem return_val
;                                                                 m3 /\
;                                                               PulseCore.BaseHeapSig.interp q
;                                                                 return_val /\
;                                                               PulseCore.BaseHeapSig.interp r m3) ==>
;                                                         FStar.IndefiniteDescription.indefinite_description_ghost
;                                                           (m1:
;                                                             PulseCore.BaseHeapSig.mem
;                                                               { PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                   m1 })
;                                                           (fun m3 ->
;                                                               PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                 m3 /\
;                                                               return_val ==
;                                                               PulseCore.BaseHeapSig.join_mem return_val
;                                                                 m3 /\
;                                                               PulseCore.BaseHeapSig.interp q
;                                                                 return_val /\
;                                                               PulseCore.BaseHeapSig.interp r m3) ==
;                                                         return_val ==>
;                                                         PulseCore.Heap2.disjoint return_val
;                                                           return_val /\
;                                                         PulseCore.Heap2.disjoint return_val
;                                                           (PulseCore.Heap2.join return_val
;                                                               return_val) /\
;                                                         (forall (pure_result: Prims.unit).
;                                                             PulseCore.Heap2.disjoint return_val
;                                                               return_val /\
;                                                             PulseCore.Heap2.disjoint (PulseCore.Heap2.join
;                                                                   return_val
;                                                                   return_val)
;                                                               return_val /\
;                                                             PulseCore.Heap2.join return_val
;                                                               (PulseCore.Heap2.join return_val
;                                                                   return_val) ==
;                                                             PulseCore.Heap2.join (PulseCore.Heap2.join
;                                                                   return_val
;                                                                   return_val)
;                                                               return_val ==>
;                                                             ((exists (m3:
;                                                                   m1:
;                                                                   PulseCore.BaseHeapSig.mem
;                                                                     { PulseCore.BaseHeapSig.disjoint_mem
;                                                                         return_val
;                                                                         m1 }).
;                                                                   PulseCore.BaseHeapSig.disjoint_mem
;                                                                     return_val
;                                                                     m3 /\
;                                                                   return_val ==
;                                                                   PulseCore.BaseHeapSig.join_mem return_val
;                                                                     m3 /\
;                                                                   PulseCore.BaseHeapSig.interp q
;                                                                     return_val /\
;                                                                   PulseCore.BaseHeapSig.interp r m3) ==>
;                                                               PulseCore.BaseHeapSig.disjoint_mem return_val
;                                                                 return_val) /\
;                                                             (forall (any_result:
;                                                                 x:
;                                                                 PulseCore.BaseHeapSig.mem
;                                                                   { exists (m3:
;                                                                       m1:
;                                                                       PulseCore.BaseHeapSig.mem
;                                                                         { PulseCore.BaseHeapSig.disjoint_mem
;                                                                             x
;                                                                             m1 }).
;                                                                       PulseCore.BaseHeapSig.disjoint_mem
;                                                                         x
;                                                                         m3 /\
;                                                                       return_val ==
;                                                                       PulseCore.BaseHeapSig.join_mem
;                                                                         x
;                                                                         m3 /\
;                                                                       PulseCore.BaseHeapSig.interp q
;                                                                         x /\
;                                                                       PulseCore.BaseHeapSig.interp r
;                                                                         m3 }).
;                                                                 return_val == any_result ==>
;                                                                 (forall (any_result:
;                                                                     PulseCore.BaseHeapSig.mem).
;                                                                     PulseCore.BaseHeapSig.join_mem return_val
;                                                                       return_val ==
;                                                                     any_result ==>
;                                                                     (forall (pure_result:
;                                                                         Prims.unit).
;                                                                         (PulseCore.BaseHeapSig.interp
;                                                                             (PulseCore.BaseHeapSig.star
;                                                                                 p
;                                                                                 q)
;                                                                             any_result <==>
;                                                                           (exists (m0:
;                                                                               PulseCore.BaseHeapSig.mem)
;                                                                               (m1:
;                                                                               PulseCore.BaseHeapSig.mem
;                                                                                 { PulseCore.BaseHeapSig.disjoint_mem
;                                                                                     m0
;                                                                                     m1 }).
;                                                                               PulseCore.BaseHeapSig.disjoint_mem
;                                                                                 m0
;                                                                                 m1 /\
;                                                                               any_result ==
;                                                                               PulseCore.BaseHeapSig.join_mem
;                                                                                 m0
;                                                                                 m1 /\
;                                                                               PulseCore.BaseHeapSig.interp
;                                                                                 p
;                                                                                 m0 /\
;                                                                               PulseCore.BaseHeapSig.interp
;                                                                                 q
;                                                                                 m1)) ==>
;                                                                         PulseCore.BaseHeapSig.disjoint_mem
;                                                                           any_result
;                                                                           return_val /\
;                                                                         (forall (pure_result:
;                                                                             Prims.unit).
;                                                                             PulseCore.BaseHeapSig.disjoint_mem
;                                                                               any_result
;                                                                               return_val ==>
;                                                                             (forall (pure_result:
;                                                                                 Prims.unit).
;                                                                                 (PulseCore.BaseHeapSig.interp
;                                                                                     (PulseCore.BaseHeapSig.star
;                                                                                         (PulseCore.BaseHeapSig.star
;                                                                                             p
;                                                                                             q)
;                                                                                         r)
;                                                                                     m <==>
;                                                                                   (exists (m0:
;                                                                                       PulseCore.BaseHeapSig.mem)
;                                                                                       (m1:
;                                                                                       PulseCore.BaseHeapSig.mem
;                                                                                         { PulseCore.BaseHeapSig.disjoint_mem
;                                                                                             m0
;                                                                                             m1 }).
;                                                                                       PulseCore.BaseHeapSig.disjoint_mem
;                                                                                         m0
;                                                                                         m1 /\
;                                                                                       m ==
;                                                                                       PulseCore.BaseHeapSig.join_mem
;                                                                                         m0
;                                                                                         m1 /\
;                                                                                       PulseCore.BaseHeapSig.interp
;                                                                                         (PulseCore.BaseHeapSig.star
;                                                                                             p
;                                                                                             q)
;                                                                                         m0 /\
;                                                                                       PulseCore.BaseHeapSig.interp
;                                                                                         r
;                                                                                         m1)) ==>
;                                                                                 PulseCore.BaseHeapSig.interp
;                                                                                   (PulseCore.BaseHeapSig.star
;                                                                                       (PulseCore.BaseHeapSig.star
;                                                                                           p
;                                                                                           q)
;                                                                                       r)
;                                                                                   m)))))))))))))))))
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let star_associative'’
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
       (HasType @x0 (PulseCore.BaseHeapSig.slprop uu___620))
       (HasType @x1 (PulseCore.BaseHeapSig.slprop uu___620))
       (HasType @x2 (PulseCore.BaseHeapSig.slprop uu___620))
       (HasType @x3 (Tm_refine_02d3621d1719de992e05d2d339d90e5c uu___620 @x0 @x1 @x2)))
      ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Prims.unit)
          ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
          (iff
           ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
           (Valid
            ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
            (ApplyTT
             (ApplyTT
              (PulseCore.BaseHeapSig.interp@tok uu___620)
              (PulseCore.BaseHeapSig.star uu___620 @x0 (PulseCore.BaseHeapSig.star uu___620 @x1 @x2)))
             @x3))
           ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
           (exists ((@x5 Term) (@x6 Term))
            (! (and
              (HasType @x5 (PulseCore.BaseHeapSig.mem uu___620))
              (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x5))
              ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
               (PulseCore.BaseHeapSig.disjoint_mem uu___620 @x5 @x6))
              ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
              (= @x3 (PulseCore.BaseHeapSig.join_mem uu___620 @x5 @x6))
              ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
               (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x0) @x5))
              ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(44,2-44,12)
               (ApplyTT
                (ApplyTT
                 (PulseCore.BaseHeapSig.interp@tok uu___620)
                 (PulseCore.BaseHeapSig.star uu___620 @x1 @x2))
                @x6)))
             :qid @query.2))))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
         (and
          ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
          (or
           label_1
           ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
           (exists ((@x5 Term))
            (! (and
              (HasType @x5 (PulseCore.BaseHeapSig.mem uu___620))
              ;; def=PulseCore.BaseHeapSig.fst(45,74-46,87); use=PulseCore.BaseHeapSig.fst(45,74-46,87)
              (exists ((@x6 Term))
               (! (and
                 (HasType @x6 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x5))
                 ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(46,4-46,23)
                 (Valid
                  ;; def=PulseCore.BaseHeapSig.fst(46,4-46,23); use=PulseCore.BaseHeapSig.fst(46,4-46,23)
                  (PulseCore.BaseHeapSig.disjoint_mem uu___620 @x5 @x6))
                 ;; def=PulseCore.BaseHeapSig.fst(46,27-46,47); use=PulseCore.BaseHeapSig.fst(46,27-46,47)
                 (= @x3 (PulseCore.BaseHeapSig.join_mem uu___620 @x5 @x6))
                 ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(46,51-46,62)
                 (Valid
                  ;; def=PulseCore.BaseHeapSig.fst(46,51-46,62); use=PulseCore.BaseHeapSig.fst(46,51-46,62)
                  (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x0) @x5))
                 ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(46,66-46,87)
                 (Valid
                  ;; def=PulseCore.BaseHeapSig.fst(46,66-46,87); use=PulseCore.BaseHeapSig.fst(46,66-46,87)
                  (ApplyTT
                   (ApplyTT
                    (PulseCore.BaseHeapSig.interp@tok uu___620)
                    (PulseCore.BaseHeapSig.star uu___620 @x1 @x2))
                   @x6)))
                :qid @query.4)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_refine_67af81dc347fbbb826c7e0adf209bede uu___620))
              ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
              (= (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 uu___620 @x3 @x0 @x1 @x2) @x5))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Tm_refine_3c2b98accccc5c0147fbd3256122c532 uu___620 @x3 @x0 @x1 @x2))
                 ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(45,11-46,87)
                 (=
                  (FStar.IndefiniteDescription.indefinite_description_ghost
                   (U_succ uu___620)
                   (PulseCore.BaseHeapSig.mem uu___620)
                   (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 uu___620 @x3 @x0 @x1 @x2))
                  @x6))
                ;; def=Prims.fst(322,2-322,58); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType
                     @x7
                     (Tm_refine_3c2b98accccc5c0147fbd3256122c532 uu___620 @x3 @x0 @x1 @x2))
                    ;; def=Prims.fst(322,26-322,41); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                    (=
                     @x7
                     (FStar.IndefiniteDescription.indefinite_description_ghost
                      (U_succ uu___620)
                      (PulseCore.BaseHeapSig.mem uu___620)
                      (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 uu___620 @x3 @x0 @x1 @x2)))
                    ;; def=PulseCore.BaseHeapSig.fst(45,6-46,87); use=PulseCore.BaseHeapSig.fst(45,6-46,87)
                    (=
                     (FStar.IndefiniteDescription.indefinite_description_ghost
                      (U_succ uu___620)
                      (PulseCore.BaseHeapSig.mem uu___620)
                      (Tm_abs_4eb70cfd7d6ff773a6fac1de4fbd4784 uu___620 @x3 @x0 @x1 @x2))
                     @x7))
                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                   (and
                    ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(48,4-48,87)
                    (or
                     label_2
                     ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(48,4-48,87)
                     (exists ((@x8 Term))
                      (! (and
                        (HasType @x8 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x7))
                        ;; def=PulseCore.BaseHeapSig.fst(48,4-48,23); use=PulseCore.BaseHeapSig.fst(48,4-48,23)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(48,4-48,23); use=PulseCore.BaseHeapSig.fst(48,4-48,23)
                         (PulseCore.BaseHeapSig.disjoint_mem uu___620 @x7 @x8))
                        ;; def=PulseCore.BaseHeapSig.fst(48,27-48,47); use=PulseCore.BaseHeapSig.fst(48,27-48,47)
                        (= @x3 (PulseCore.BaseHeapSig.join_mem uu___620 @x7 @x8))
                        ;; def=PulseCore.BaseHeapSig.fst(48,51-48,62); use=PulseCore.BaseHeapSig.fst(48,51-48,62)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(48,51-48,62); use=PulseCore.BaseHeapSig.fst(48,51-48,62)
                         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x0) @x7))
                        ;; def=PulseCore.BaseHeapSig.fst(48,66-48,87); use=PulseCore.BaseHeapSig.fst(48,66-48,87)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(48,66-48,87); use=PulseCore.BaseHeapSig.fst(48,66-48,87)
                         (ApplyTT
                          (ApplyTT
                           (PulseCore.BaseHeapSig.interp@tok uu___620)
                           (PulseCore.BaseHeapSig.star uu___620 @x1 @x2))
                          @x8)))
                       :qid @query.8)))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d uu___620 @x7))
                        ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                        (=
                         (Tm_abs_328d47536c27eb86931ae09571c69c1d uu___620 @x7 @x3 @x0 @x1 @x2)
                         @x8))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType
                            @x9
                            (Tm_refine_58a968e343818aee6a11c7eac8f9413d uu___620 @x7 @x3 @x0 @x1 @x2))
                           ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(47,12-48,87)
                           (=
                            (FStar.IndefiniteDescription.indefinite_description_ghost
                             (U_succ uu___620)
                             (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x7)
                             (Tm_abs_328d47536c27eb86931ae09571c69c1d uu___620 @x7 @x3 @x0 @x1 @x2))
                            @x9))
                          ;; def=Prims.fst(322,2-322,58); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType
                               @x10
                               (Tm_refine_58a968e343818aee6a11c7eac8f9413d
                                uu___620
                                @x7
                                @x3
                                @x0
                                @x1
                                @x2))
                              ;; def=Prims.fst(322,26-322,41); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                              (=
                               @x10
                               (FStar.IndefiniteDescription.indefinite_description_ghost
                                (U_succ uu___620)
                                (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x7)
                                (Tm_abs_328d47536c27eb86931ae09571c69c1d
                                 uu___620
                                 @x7
                                 @x3
                                 @x0
                                 @x1
                                 @x2)))
                              ;; def=PulseCore.BaseHeapSig.fst(47,6-48,87); use=PulseCore.BaseHeapSig.fst(47,6-48,87)
                              (=
                               (FStar.IndefiniteDescription.indefinite_description_ghost
                                (U_succ uu___620)
                                (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x7)
                                (Tm_abs_328d47536c27eb86931ae09571c69c1d
                                 uu___620
                                 @x7
                                 @x3
                                 @x0
                                 @x1
                                 @x2))
                               @x10))
                             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 Prims.unit)
                                 ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                 (iff
                                  ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                  (Valid
                                   ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                   (ApplyTT
                                    (ApplyTT
                                     (PulseCore.BaseHeapSig.interp@tok uu___620)
                                     (PulseCore.BaseHeapSig.star uu___620 @x1 @x2))
                                    @x10))
                                  ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                  (exists ((@x12 Term) (@x13 Term))
                                   (! (and
                                     (HasType @x12 (PulseCore.BaseHeapSig.mem uu___620))
                                     (HasType
                                      @x13
                                      (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x12))
                                     ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                     (Valid
                                      ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                      (PulseCore.BaseHeapSig.disjoint_mem uu___620 @x12 @x13))
                                     ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                     (= @x10 (PulseCore.BaseHeapSig.join_mem uu___620 @x12 @x13))
                                     ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                     (Valid
                                      ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                      (ApplyTT
                                       (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x1)
                                       @x12))
                                     ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                     (Valid
                                      ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(49,2-49,12)
                                      (ApplyTT
                                       (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x2)
                                       @x13)))
                                    :qid @query.13))))
                                ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                (and
                                 ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
                                 (or
                                  label_3
                                  ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
                                  (exists ((@x12 Term))
                                   (! (and
                                     (HasType @x12 (PulseCore.BaseHeapSig.mem uu___620))
                                     ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(50,74-51,77)
                                     (exists ((@x13 Term))
                                      (! (and
                                        (HasType
                                         @x13
                                         (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___620 @x12))
                                        ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(51,4-51,22)
                                        (Valid
                                         ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(51,4-51,22)
                                         (PulseCore.BaseHeapSig.disjoint_mem uu___620 @x12 @x13))
                                        ;; def=PulseCore.BaseHeapSig.fst(51,26-51,47); use=PulseCore.BaseHeapSig.fst(51,26-51,47)
                                        (= @x10 (PulseCore.BaseHeapSig.join_mem uu___620 @x12 @x13))
                                        ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(51,51-51,62)
                                        (Valid
                                         ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(51,51-51,62)
                                         (ApplyTT
                                          (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x1)
                                          @x12))
                                        ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(51,66-51,77)
                                        (Valid
                                         ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(51,66-51,77)
                                         (ApplyTT
                                          (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___620) @x2)
                                          @x13)))
                                       :qid @query.15)))
                                    :qid @query.14)))
                                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x12
                                      (Tm_refine_67af81dc347fbbb826c7e0adf209bede uu___620))
                                     ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                     (=
                                      (Tm_abs_d32d418527120cb7a86c502b346cf0a1 uu___620 @x10 @x1 @x2)
                                      @x12))
                                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x13
                                         (Tm_refine_edf53c065c2930c1504ca4ccc04da271
                                          uu___620
                                          @x10
                                          @x1
                                          @x2))
                                        ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(50,11-51,77)
                                        (=
                                         (FStar.IndefiniteDescription.indefinite_description_ghost
                                          (U_succ uu___620)
                                          (PulseCore.BaseHeapSig.mem uu___620)
                                          (Tm_abs_d32d418527120cb7a86c502b346cf0a1
                                           uu___620
                                           @x10
                                           @x1
                                           @x2))
                                         @x13))
                                       ;; def=Prims.fst(322,2-322,58); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x14
                                            (Tm_refine_edf53c065c2930c1504ca4ccc04da271
                                             uu___620
                                             @x10
                                             @x1
                                             @x2))
                                           ;; def=Prims.fst(322,26-322,41); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                           (=
                                            @x14
                                            (FStar.IndefiniteDescription.indefinite_description_ghost
                                             (U_succ uu___620)
                                             (PulseCore.BaseHeapSig.mem uu___620)
                                             (Tm_abs_d32d418527120cb7a86c502b346cf0a1
                                              uu___620
                                              @x10
                                              @x1
                                              @x2)))
                                           ;; def=PulseCore.BaseHeapSig.fst(50,6-51,77); use=PulseCore.BaseHeapSig.fst(50,6-51,77)
                                           (=
                                            (FStar.IndefiniteDescription.indefinite_description_ghost
                                             (U_succ uu___620)
                                             (PulseCore.BaseHeapSig.mem uu___620)
                                             (Tm_abs_d32d418527120cb7a86c502b346cf0a1
                                              uu___620
                                              @x10
                                              @x1
                                              @x2))
                                            @x14))
                                          ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                          (and
                                           ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(53,4-53,77)
                                           (or
                                            label_4
                                            ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.BaseHeapSig.fst(53,4-53,77)
                                            (exists ((@x15 Term))
                                             (! (and
                                               (HasType
                                                @x15
                                                (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                 uu___620
                                                 @x14))
                                               ;; def=PulseCore.BaseHeapSig.fst(53,4-53,22); use=PulseCore.BaseHeapSig.fst(53,4-53,22)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(53,4-53,22); use=PulseCore.BaseHeapSig.fst(53,4-53,22)
                                                (PulseCore.BaseHeapSig.disjoint_mem
                                                 uu___620
                                                 @x14
                                                 @x15))
                                               ;; def=PulseCore.BaseHeapSig.fst(53,26-53,47); use=PulseCore.BaseHeapSig.fst(53,26-53,47)
                                               (=
                                                @x10
                                                (PulseCore.BaseHeapSig.join_mem uu___620 @x14 @x15))
                                               ;; def=PulseCore.BaseHeapSig.fst(53,51-53,62); use=PulseCore.BaseHeapSig.fst(53,51-53,62)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(53,51-53,62); use=PulseCore.BaseHeapSig.fst(53,51-53,62)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (PulseCore.BaseHeapSig.interp@tok uu___620)
                                                  @x1)
                                                 @x14))
                                               ;; def=PulseCore.BaseHeapSig.fst(53,66-53,77); use=PulseCore.BaseHeapSig.fst(53,66-53,77)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(53,66-53,77); use=PulseCore.BaseHeapSig.fst(53,66-53,77)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (PulseCore.BaseHeapSig.interp@tok uu___620)
                                                  @x2)
                                                 @x15)))
                                              :qid @query.19)))
                                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Tm_refine_d6aa7cfa3dd6374906489feb54abdb1d
                                                 uu___620
                                                 @x14))
                                               ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                               (=
                                                (Tm_abs_5760a6ba71de100048b0678c115c0868
                                                 uu___620
                                                 @x14
                                                 @x10
                                                 @x1
                                                 @x2)
                                                @x15))
                                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x16
                                                   (Tm_refine_1c52b1410972da7ae984dca06d81b0ee
                                                    uu___620
                                                    @x14
                                                    @x10
                                                    @x1
                                                    @x2))
                                                  ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.BaseHeapSig.fst(52,11-53,77)
                                                  (=
                                                   (FStar.IndefiniteDescription.indefinite_description_ghost
                                                    (U_succ uu___620)
                                                    (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                     uu___620
                                                     @x14)
                                                    (Tm_abs_5760a6ba71de100048b0678c115c0868
                                                     uu___620
                                                     @x14
                                                     @x10
                                                     @x1
                                                     @x2))
                                                   @x16))
                                                 ;; def=Prims.fst(322,2-322,58); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                 (forall ((@x17 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x17
                                                      (Tm_refine_1c52b1410972da7ae984dca06d81b0ee
                                                       uu___620
                                                       @x14
                                                       @x10
                                                       @x1
                                                       @x2))
                                                     ;; def=Prims.fst(322,26-322,41); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                     (=
                                                      @x17
                                                      (FStar.IndefiniteDescription.indefinite_description_ghost
                                                       (U_succ uu___620)
                                                       (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                        uu___620
                                                        @x14)
                                                       (Tm_abs_5760a6ba71de100048b0678c115c0868
                                                        uu___620
                                                        @x14
                                                        @x10
                                                        @x1
                                                        @x2)))
                                                     ;; def=PulseCore.BaseHeapSig.fst(52,6-53,77); use=PulseCore.BaseHeapSig.fst(52,6-53,77)
                                                     (=
                                                      (FStar.IndefiniteDescription.indefinite_description_ghost
                                                       (U_succ uu___620)
                                                       (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                        uu___620
                                                        @x14)
                                                       (Tm_abs_5760a6ba71de100048b0678c115c0868
                                                        uu___620
                                                        @x14
                                                        @x10
                                                        @x1
                                                        @x2))
                                                      @x17))
                                                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                    (and
                                                     ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                     (or
                                                      label_5
                                                      ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                      (Valid
                                                       ;; def=PulseCore.Heap2.fsti(107,6-107,20); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                       (PulseCore.Heap2.disjoint uu___620 @x14 @x17)))
                                                     ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                     (or
                                                      label_6
                                                      ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                      (Valid
                                                       ;; def=PulseCore.Heap2.fsti(108,6-108,30); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                       (PulseCore.Heap2.disjoint
                                                        uu___620
                                                        @x7
                                                        (PulseCore.Heap2.join uu___620 @x14 @x17))))
                                                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x18 Prims.unit)
                                                         ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                         (Valid
                                                          ;; def=PulseCore.Heap2.fsti(110,7-110,21); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                          (PulseCore.Heap2.disjoint
                                                           uu___620
                                                           @x7
                                                           @x14))
                                                         ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                         (Valid
                                                          ;; def=PulseCore.Heap2.fsti(111,7-111,31); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                          (PulseCore.Heap2.disjoint
                                                           uu___620
                                                           (PulseCore.Heap2.join uu___620 @x7 @x14)
                                                           @x17))
                                                         ;; def=PulseCore.Heap2.fsti(112,7-112,51); use=PulseCore.BaseHeapSig.fst(54,5-54,21)
                                                         (=
                                                          (PulseCore.Heap2.join
                                                           uu___620
                                                           @x7
                                                           (PulseCore.Heap2.join uu___620 @x14 @x17))
                                                          (PulseCore.Heap2.join
                                                           uu___620
                                                           (PulseCore.Heap2.join uu___620 @x7 @x14)
                                                           @x17)))
                                                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                        (and
                                                         (implies
                                                          ;; def=PulseCore.BaseHeapSig.fst(50,74-51,77); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                          (exists ((@x19 Term))
                                                           (! (and
                                                             (HasType
                                                              @x19
                                                              (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                               uu___620
                                                               @x14))
                                                             ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                             (Valid
                                                              ;; def=PulseCore.BaseHeapSig.fst(51,4-51,22); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                              (PulseCore.BaseHeapSig.disjoint_mem
                                                               uu___620
                                                               @x14
                                                               @x19))
                                                             ;; def=PulseCore.BaseHeapSig.fst(51,26-51,47); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                             (=
                                                              @x10
                                                              (PulseCore.BaseHeapSig.join_mem
                                                               uu___620
                                                               @x14
                                                               @x19))
                                                             ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                             (Valid
                                                              ;; def=PulseCore.BaseHeapSig.fst(51,51-51,62); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (PulseCore.BaseHeapSig.interp@tok
                                                                 uu___620)
                                                                @x1)
                                                               @x14))
                                                             ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                             (Valid
                                                              ;; def=PulseCore.BaseHeapSig.fst(51,66-51,77); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (PulseCore.BaseHeapSig.interp@tok
                                                                 uu___620)
                                                                @x2)
                                                               @x19)))
                                                            :qid @query.24))
                                                          ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                          (or
                                                           label_7
                                                           ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                           (Valid
                                                            ;; def=PulseCore.BaseHeapSig.fsti(15,32-15,50); use=PulseCore.BaseHeapSig.fst(55,24-55,26)
                                                            (PulseCore.BaseHeapSig.disjoint_mem
                                                             uu___620
                                                             @x7
                                                             @x14))))
                                                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                         (forall ((@x19 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x19
                                                              (Tm_refine_edf53c065c2930c1504ca4ccc04da271
                                                               uu___620
                                                               @x10
                                                               @x1
                                                               @x2))
                                                             ;; def=PulseCore.BaseHeapSig.fsti(15,23-15,25); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                             (= @x14 @x19))
                                                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(44,2-58,27)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x20
                                                                 (PulseCore.BaseHeapSig.mem uu___620))
                                                                ;; def=PulseCore.BaseHeapSig.fst(55,6-55,26); use=PulseCore.BaseHeapSig.fst(55,6-55,26)
                                                                (=
                                                                 (PulseCore.BaseHeapSig.join_mem
                                                                  uu___620
                                                                  @x7
                                                                  @x14)
                                                                 @x20))
                                                               ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                               (forall ((@x21 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x21 Prims.unit)
                                                                   ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                   (iff
                                                                    ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                    (Valid
                                                                     ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (PulseCore.BaseHeapSig.interp@tok
                                                                        uu___620)
                                                                       (PulseCore.BaseHeapSig.star
                                                                        uu___620
                                                                        @x0
                                                                        @x1))
                                                                      @x20))
                                                                    ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                    (exists
                                                                      ((@x22 Term) (@x23 Term))
                                                                     (! (and
                                                                       (HasType
                                                                        @x22
                                                                        (PulseCore.BaseHeapSig.mem
                                                                         uu___620))
                                                                       (HasType
                                                                        @x23
                                                                        (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                                         uu___620
                                                                         @x22))
                                                                       ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                       (Valid
                                                                        ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                        (PulseCore.BaseHeapSig.disjoint_mem
                                                                         uu___620
                                                                         @x22
                                                                         @x23))
                                                                       ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                       (=
                                                                        @x20
                                                                        (PulseCore.BaseHeapSig.join_mem
                                                                         uu___620
                                                                         @x22
                                                                         @x23))
                                                                       ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                       (Valid
                                                                        ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (PulseCore.BaseHeapSig.interp@tok
                                                                           uu___620)
                                                                          @x0)
                                                                         @x22))
                                                                       ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                       (Valid
                                                                        ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(56,2-56,12)
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (PulseCore.BaseHeapSig.interp@tok
                                                                           uu___620)
                                                                          @x1)
                                                                         @x23)))
                                                                      :qid @query.28))))
                                                                  ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                  (and
                                                                   ;; def=PulseCore.BaseHeapSig.fst(57,9-57,28); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                   (or
                                                                    label_8
                                                                    ;; def=PulseCore.BaseHeapSig.fst(57,9-57,28); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                    (Valid
                                                                     ;; def=PulseCore.BaseHeapSig.fst(57,9-57,28); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                     (PulseCore.BaseHeapSig.disjoint_mem
                                                                      uu___620
                                                                      @x20
                                                                      @x17)))
                                                                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                   (forall ((@x22 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x22 Prims.unit)
                                                                       ;; def=PulseCore.BaseHeapSig.fst(57,9-57,28); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                       (Valid
                                                                        ;; def=PulseCore.BaseHeapSig.fst(57,9-57,28); use=PulseCore.BaseHeapSig.fst(57,2-57,8)
                                                                        (PulseCore.BaseHeapSig.disjoint_mem
                                                                         uu___620
                                                                         @x20
                                                                         @x17)))
                                                                      ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                      (forall ((@x23 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x23 Prims.unit)
                                                                          ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                          (iff
                                                                           ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                           (Valid
                                                                            ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (PulseCore.BaseHeapSig.interp@tok
                                                                               uu___620)
                                                                              (PulseCore.BaseHeapSig.star
                                                                               uu___620
                                                                               (PulseCore.BaseHeapSig.star
                                                                                uu___620
                                                                                @x0
                                                                                @x1)
                                                                               @x2))
                                                                             @x3))
                                                                           ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                           (exists
                                                                             ((@x24 Term)
                                                                              (@x25 Term))
                                                                            (! (and
                                                                              (HasType
                                                                               @x24
                                                                               (PulseCore.BaseHeapSig.mem
                                                                                uu___620))
                                                                              (HasType
                                                                               @x25
                                                                               (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80
                                                                                uu___620
                                                                                @x24))
                                                                              ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                              (Valid
                                                                               ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                               (PulseCore.BaseHeapSig.disjoint_mem
                                                                                uu___620
                                                                                @x24
                                                                                @x25))
                                                                              ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                              (=
                                                                               @x3
                                                                               (PulseCore.BaseHeapSig.join_mem
                                                                                uu___620
                                                                                @x24
                                                                                @x25))
                                                                              ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                              (Valid
                                                                               ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (PulseCore.BaseHeapSig.interp@tok
                                                                                  uu___620)
                                                                                 (PulseCore.BaseHeapSig.star
                                                                                  uu___620
                                                                                  @x0
                                                                                  @x1))
                                                                                @x24))
                                                                              ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                              (Valid
                                                                               ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(58,2-58,12)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (PulseCore.BaseHeapSig.interp@tok
                                                                                  uu___620)
                                                                                 @x2)
                                                                                @x25)))
                                                                             :qid @query.31))))
                                                                         ;; def=PulseCore.BaseHeapSig.fst(43,11-43,41); use=PulseCore.BaseHeapSig.fst(58,2-58,27)
                                                                         (or
                                                                          label_9
                                                                          ;; def=PulseCore.BaseHeapSig.fst(43,11-43,41); use=PulseCore.BaseHeapSig.fst(58,2-58,27)
                                                                          (Valid
                                                                           ;; def=PulseCore.BaseHeapSig.fst(43,11-43,41); use=PulseCore.BaseHeapSig.fst(58,2-58,27)
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (PulseCore.BaseHeapSig.interp@tok
                                                                              uu___620)
                                                                             (PulseCore.BaseHeapSig.star
                                                                              uu___620
                                                                              (PulseCore.BaseHeapSig.star
                                                                               uu___620
                                                                               @x0
                                                                               @x1)
                                                                              @x2))
                                                                            @x3))))
                                                                        :qid @query.30)))
                                                                     :qid @query.29))))
                                                                 :qid @query.27)))
                                                              :qid @query.26)))
                                                           :qid @query.25))))
                                                       :qid @query.23))))
                                                   :qid @query.22)))
                                                :qid @query.21)))
                                             :qid @query.20))))
                                         :qid @query.18)))
                                      :qid @query.17)))
                                   :qid @query.16))))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9))))
                  :qid @query.7)))
               :qid @query.6)))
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

; QUERY ID: (PulseCore.BaseHeapSig.star_associative', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.BaseHeapSig.star_associative'; Namespace PulseCore.BaseHeapSig
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_c63f192c5407773923e180b7bae2b0aa))
  :named @kick_partial_app_c63f192c5407773923e180b7bae2b0aa))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___61 () Universe)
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
    :qid @kick_partial_app_069db9edd224abb6c066dd3bf4139965))
  :named @kick_partial_app_069db9edd224abb6c066dd3bf4139965))



; _: squash (interp (star p (star q r)) m) -> squash (interp (star (star p q) r) m)
(declare-fun Tm_arrow_748ac030cb1f36358e5a0f7869437f8e (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))
  :named kinding_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u2 @x3 @x4 @x5 @x6)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))
; interpretation_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
      (forall ((@x6 Term))
       (! (implies
         (HasType
          @x6
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u1)
             (PulseCore.BaseHeapSig.star @u1 @x2 (PulseCore.BaseHeapSig.star @u1 @x3 @x4)))
            @x5)))
         (HasType
          (ApplyTT @x0 @x6)
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u1)
             (PulseCore.BaseHeapSig.star @u1 (PulseCore.BaseHeapSig.star @u1 @x2 @x3) @x4))
            @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e @u1 @x2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_748ac030cb1f36358e5a0f7869437f8e))


(declare-fun Tm_refine_6f942d8fdf9fb6170940744f9bc33570 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6f942d8fdf9fb6170940744f9bc33570))
  :named refinement_kinding_Tm_refine_6f942d8fdf9fb6170940744f9bc33570))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
      (implies
       ;; def=PulseCore.BaseHeapSig.fst(62,14-62,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(62,14-62,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.star @u2 @x4 @x5)))
         @x6))
       ;; def=PulseCore.BaseHeapSig.fst(62,47-62,75); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(62,47-62,75); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 (PulseCore.BaseHeapSig.star @u2 @x3 @x4) @x5))
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6f942d8fdf9fb6170940744f9bc33570))
  :named refinement_interpretation_Tm_refine_6f942d8fdf9fb6170940744f9bc33570))
; haseq for Tm_refine_6f942d8fdf9fb6170940744f9bc33570
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6f942d8fdf9fb6170940744f9bc33570))
  :named haseqTm_refine_6f942d8fdf9fb6170940744f9bc33570))










; _: squash (interp (star (star p q) r) m) -> squash (interp (star p (star q r)) m)
(declare-fun Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))
  :named kinding_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u2 @x3 @x4 @x5 @x6)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))
; interpretation_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
      (forall ((@x6 Term))
       (! (implies
         (HasType
          @x6
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u1)
             (PulseCore.BaseHeapSig.star @u1 (PulseCore.BaseHeapSig.star @u1 @x2 @x3) @x4))
            @x5)))
         (HasType
          (ApplyTT @x0 @x6)
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u1)
             (PulseCore.BaseHeapSig.star @u1 @x2 (PulseCore.BaseHeapSig.star @u1 @x3 @x4)))
            @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad @u1 @x2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad))


(declare-fun Tm_refine_9ca23039f9243da2b0d38fb9694cf821 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ca23039f9243da2b0d38fb9694cf821))
  :named refinement_kinding_Tm_refine_9ca23039f9243da2b0d38fb9694cf821))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
      (implies
       ;; def=PulseCore.BaseHeapSig.fst(65,14-65,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(65,14-65,42); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 (PulseCore.BaseHeapSig.star @u2 @x3 @x4) @x5))
         @x6))
       ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.star @u2 @x4 @x5)))
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9ca23039f9243da2b0d38fb9694cf821))
  :named refinement_interpretation_Tm_refine_9ca23039f9243da2b0d38fb9694cf821))
; haseq for Tm_refine_9ca23039f9243da2b0d38fb9694cf821
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9ca23039f9243da2b0d38fb9694cf821))
  :named haseqTm_refine_9ca23039f9243da2b0d38fb9694cf821))






(declare-fun Tm_refine_3b0e69733d84ffdacb59f33f7187f603 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b0e69733d84ffdacb59f33f7187f603))
  :named refinement_kinding_Tm_refine_3b0e69733d84ffdacb59f33f7187f603))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
      (iff
       ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.star @u2 @x4 @x5)))
         @x6))
       ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.star @u2 (PulseCore.BaseHeapSig.star @u2 @x3 @x4) @x5))
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3b0e69733d84ffdacb59f33f7187f603))
  :named refinement_interpretation_Tm_refine_3b0e69733d84ffdacb59f33f7187f603))
; haseq for Tm_refine_3b0e69733d84ffdacb59f33f7187f603
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3b0e69733d84ffdacb59f33f7187f603))
  :named haseqTm_refine_3b0e69733d84ffdacb59f33f7187f603))
; x: mem -> squash (interp (star p (star q r)) x <==> interp (star (star p q) r) x)
(declare-fun Tm_arrow_508f194468553d4adf0a85dab1493a18 (Universe Term Term Term) Term)
; kinding_Tm_arrow_508f194468553d4adf0a85dab1493a18
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_508f194468553d4adf0a85dab1493a18))
  :named kinding_Tm_arrow_508f194468553d4adf0a85dab1493a18))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u2 @x3 @x4 @x5)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_508f194468553d4adf0a85dab1493a18))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_508f194468553d4adf0a85dab1493a18))
; interpretation_Tm_arrow_508f194468553d4adf0a85dab1493a18
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_3b0e69733d84ffdacb59f33f7187f603 @u1 @x2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_508f194468553d4adf0a85dab1493a18.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_508f194468553d4adf0a85dab1493a18 @u1 @x2 @x3 @x4)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_508f194468553d4adf0a85dab1493a18))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_508f194468553d4adf0a85dab1493a18))


(declare-fun Tm_refine_78414783a36337f46cc390fb771bb36c (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_78414783a36337f46cc390fb771bb36c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_78414783a36337f46cc390fb771bb36c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_78414783a36337f46cc390fb771bb36c))
  :named refinement_kinding_Tm_refine_78414783a36337f46cc390fb771bb36c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_78414783a36337f46cc390fb771bb36c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
         (iff
          ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u2)
             (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.star @u2 @x4 @x5)))
            @x6))
          ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u2)
             (PulseCore.BaseHeapSig.star @u2 (PulseCore.BaseHeapSig.star @u2 @x3 @x4) @x5))
            @x6))))
        :qid refinement_interpretation_Tm_refine_78414783a36337f46cc390fb771bb36c.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_78414783a36337f46cc390fb771bb36c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_78414783a36337f46cc390fb771bb36c))
  :named refinement_interpretation_Tm_refine_78414783a36337f46cc390fb771bb36c))
; haseq for Tm_refine_78414783a36337f46cc390fb771bb36c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_78414783a36337f46cc390fb771bb36c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_78414783a36337f46cc390fb771bb36c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_78414783a36337f46cc390fb771bb36c))
  :named haseqTm_refine_78414783a36337f46cc390fb771bb36c))





; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop)
;   (q: PulseCore.BaseHeapSig.slprop)
;   (r: PulseCore.BaseHeapSig.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p q) r ==
;         PulseCore.BaseHeapSig.star p (PulseCore.BaseHeapSig.star q r) ==>
;         p pure_result) ==>
;     (forall (m: PulseCore.BaseHeapSig.mem).
;         (* - Could not prove post-condition *)
;         (forall (_:
;             Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                       (PulseCore.BaseHeapSig.star q r))
;                   m)).
;             (* - Could not prove post-condition *)
;             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                   (PulseCore.BaseHeapSig.star q r))
;               m) /\
;         (forall (any_result:
;             (
;                   _:
;                     Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                               (PulseCore.BaseHeapSig.star q r))
;                           m)
;                 -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                                 p
;                                 q)
;                             r)
;                         m)))
;             (any_result:
;             Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                       (PulseCore.BaseHeapSig.star q r))
;                   m ==>
;                 PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                           p
;                           q)
;                       r)
;                   m))
;             (any_result:
;             Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                       (PulseCore.BaseHeapSig.star q r))
;                   m ==>
;                 PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                           p
;                           q)
;                       r)
;                   m)).
;             (forall (_:
;                 Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                               p
;                               q)
;                           r)
;                       m)).
;                 (* - Could not prove post-condition *)
;                 forall (pure_result: Prims.unit).
;                   PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p q) r ==
;                   PulseCore.BaseHeapSig.star r (PulseCore.BaseHeapSig.star p q) ==>
;                   (forall (pure_result: Prims.unit).
;                       PulseCore.BaseHeapSig.star p q == PulseCore.BaseHeapSig.star q p ==>
;                       (forall (pure_result: Prims.unit).
;                           PulseCore.BaseHeapSig.star p (PulseCore.BaseHeapSig.star q r) ==
;                           PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star q r) p ==>
;                           (forall (pure_result: Prims.unit).
;                               PulseCore.BaseHeapSig.star q r == PulseCore.BaseHeapSig.star r q ==>
;                               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star r
;                                     (PulseCore.BaseHeapSig.star q p))
;                                 m /\
;                               (forall (any_result: PulseCore.BaseHeapSig.mem).
;                                   m == any_result ==>
;                                   (forall (any_result:
;                                       Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star
;                                                 (PulseCore.BaseHeapSig.star r q)
;                                                 p)
;                                             m)).
;                                       PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                                                 r
;                                                 q)
;                                             p)
;                                         m ==>
;                                       PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                                             (PulseCore.BaseHeapSig.star q r))
;                                         m)))))) /\
;             (forall (any_result:
;                 (
;                       _:
;                         Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                                       p
;                                       q)
;                                   r)
;                               m)
;                     -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                                 (PulseCore.BaseHeapSig.star q r))
;                             m)))
;                 (any_result:
;                 Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                               p
;                               q)
;                           r)
;                       m ==>
;                     PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                           (PulseCore.BaseHeapSig.star q r))
;                       m)).
;                 (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                             p
;                             q)
;                         r)
;                     m ==>
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                         (PulseCore.BaseHeapSig.star q r))
;                     m) ==>
;                 (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                         (PulseCore.BaseHeapSig.star q r))
;                     m <==>
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                             p
;                             q)
;                         r)
;                     m)))) /\
;     (forall (any_result:
;         (x: PulseCore.BaseHeapSig.mem
;             -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                         (PulseCore.BaseHeapSig.star q r))
;                     x <==>
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star
;                             p
;                             q)
;                         r)
;                     x)))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                     (PulseCore.BaseHeapSig.star q r))
;                 x <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p
;                         q)
;                     r)
;                 x))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                     (PulseCore.BaseHeapSig.star q r))
;                 x <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p
;                         q)
;                     r)
;                 x))
;         (pure_result: Prims.unit).
;         ((forall (c: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                     (PulseCore.BaseHeapSig.star q r))
;                 c <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p
;                         q)
;                     r)
;                 c) ==>
;           PulseCore.BaseHeapSig.star p (PulseCore.BaseHeapSig.star q r) ==
;           PulseCore.BaseHeapSig.star (PulseCore.BaseHeapSig.star p q) r) ==>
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
       (HasType @x0 (PulseCore.BaseHeapSig.slprop uu___61))
       (HasType @x1 (PulseCore.BaseHeapSig.slprop uu___61))
       (HasType @x2 (PulseCore.BaseHeapSig.slprop uu___61)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(60,35-60,75); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(60,35-60,75); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
               (=
                (PulseCore.BaseHeapSig.star uu___61 (PulseCore.BaseHeapSig.star uu___61 @x0 @x1) @x2)
                (PulseCore.BaseHeapSig.star uu___61 @x0 (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(61,2-73,63); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (PulseCore.BaseHeapSig.mem uu___61))
             ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
             (and
              ;; def=PulseCore.BaseHeapSig.fst(61,90-72,3); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
              (forall ((@x5 Term))
               (! (implies
                 (HasType
                  @x5
                  (Prims.squash
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___61)
                     (PulseCore.BaseHeapSig.star
                      uu___61
                      @x0
                      (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                    @x4)))
                 ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(63,30-63,31)
                 (or
                  label_3
                  ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(63,30-63,31)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(63,30-63,31)
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___61)
                     (PulseCore.BaseHeapSig.star
                      uu___61
                      @x0
                      (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                    @x4))))
                :qid @query.4))
              ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (Tm_arrow_748ac030cb1f36358e5a0f7869437f8e uu___61 @x0 @x1 @x2 @x4))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType
                     @x6
                     (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 uu___61 @x0 @x1 @x2 @x4))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType
                        @x7
                        (Tm_refine_6f942d8fdf9fb6170940744f9bc33570 uu___61 @x0 @x1 @x2 @x4))
                       ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                       (and
                        ;; def=PulseCore.BaseHeapSig.fst(61,90-72,3); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType
                            @x8
                            (Prims.squash
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___61)
                               (PulseCore.BaseHeapSig.star
                                uu___61
                                (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                @x2))
                              @x4)))
                           ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(66,6-66,22)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=PulseCore.BaseHeapSig.fsti(65,43-65,65); use=PulseCore.BaseHeapSig.fst(66,6-66,22)
                               (=
                                (PulseCore.BaseHeapSig.star
                                 uu___61
                                 (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                 @x2)
                                (PulseCore.BaseHeapSig.star
                                 uu___61
                                 @x2
                                 (PulseCore.BaseHeapSig.star uu___61 @x0 @x1))))
                              ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(67,6-67,22)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.unit)
                                  ;; def=PulseCore.BaseHeapSig.fsti(65,43-65,65); use=PulseCore.BaseHeapSig.fst(67,6-67,22)
                                  (=
                                   (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                   (PulseCore.BaseHeapSig.star uu___61 @x1 @x0)))
                                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(68,6-68,22)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.unit)
                                     ;; def=PulseCore.BaseHeapSig.fsti(65,43-65,65); use=PulseCore.BaseHeapSig.fst(68,6-68,22)
                                     (=
                                      (PulseCore.BaseHeapSig.star
                                       uu___61
                                       @x0
                                       (PulseCore.BaseHeapSig.star uu___61 @x1 @x2))
                                      (PulseCore.BaseHeapSig.star
                                       uu___61
                                       (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)
                                       @x0)))
                                    ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(69,6-69,22)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.unit)
                                        ;; def=PulseCore.BaseHeapSig.fsti(65,43-65,65); use=PulseCore.BaseHeapSig.fst(69,6-69,22)
                                        (=
                                         (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)
                                         (PulseCore.BaseHeapSig.star uu___61 @x2 @x1)))
                                       ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(65,84-71,5)
                                       (and
                                        ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(70,30-70,31)
                                        (or
                                         label_4
                                         ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(70,30-70,31)
                                         (Valid
                                          ;; def=PulseCore.BaseHeapSig.fst(42,48-42,76); use=PulseCore.BaseHeapSig.fst(70,30-70,31)
                                          (ApplyTT
                                           (ApplyTT
                                            (PulseCore.BaseHeapSig.interp@tok uu___61)
                                            (PulseCore.BaseHeapSig.star
                                             uu___61
                                             @x2
                                             (PulseCore.BaseHeapSig.star uu___61 @x1 @x0)))
                                           @x4)))
                                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(65,84-71,5)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (PulseCore.BaseHeapSig.mem uu___61))
                                            ;; def=PulseCore.BaseHeapSig.fst(42,39-61,20); use=PulseCore.BaseHeapSig.fst(65,84-71,5)
                                            (= @x4 @x13))
                                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(65,84-71,5)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x14
                                                (Prims.squash
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (PulseCore.BaseHeapSig.interp@tok uu___61)
                                                   (PulseCore.BaseHeapSig.star
                                                    uu___61
                                                    (PulseCore.BaseHeapSig.star uu___61 @x2 @x1)
                                                    @x0))
                                                  @x4)))
                                               ;; def=PulseCore.BaseHeapSig.fst(43,11-43,41); use=PulseCore.BaseHeapSig.fst(70,6-70,23)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(43,11-43,41); use=PulseCore.BaseHeapSig.fst(70,6-70,23)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (PulseCore.BaseHeapSig.interp@tok uu___61)
                                                  (PulseCore.BaseHeapSig.star
                                                   uu___61
                                                   (PulseCore.BaseHeapSig.star uu___61 @x2 @x1)
                                                   @x0))
                                                 @x4)))
                                              ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(70,6-70,31)
                                              (or
                                               label_5
                                               ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(70,6-70,31)
                                               (Valid
                                                ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(70,6-70,31)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (PulseCore.BaseHeapSig.interp@tok uu___61)
                                                  (PulseCore.BaseHeapSig.star
                                                   uu___61
                                                   @x0
                                                   (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                                                 @x4))))
                                             :qid @query.14)))
                                          :qid @query.13))))
                                      :qid @query.12)))
                                   :qid @query.11)))
                                :qid @query.10)))
                             :qid @query.9)))
                          :qid @query.8))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType
                            @x8
                            (Tm_arrow_ffc66074055f9f3a7aeffca9bbd2a8ad uu___61 @x0 @x1 @x2 @x4))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,90-72,3)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType
                                @x9
                                (Tm_refine_9ca23039f9243da2b0d38fb9694cf821 uu___61 @x0 @x1 @x2 @x4))
                               ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                               (implies
                                ;; def=PulseCore.BaseHeapSig.fst(65,14-65,42); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(65,14-65,42); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                 (ApplyTT
                                  (ApplyTT
                                   (PulseCore.BaseHeapSig.interp@tok uu___61)
                                   (PulseCore.BaseHeapSig.star
                                    uu___61
                                    (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                    @x2))
                                  @x4))
                                ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(65,47-65,75); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                 (ApplyTT
                                  (ApplyTT
                                   (PulseCore.BaseHeapSig.interp@tok uu___61)
                                   (PulseCore.BaseHeapSig.star
                                    uu___61
                                    @x0
                                    (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                                  @x4))))
                              ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                              (or
                               label_6
                               ;; def=PulseCore.BaseHeapSig.fst(61,22-61,84); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                               (iff
                                ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(61,22-61,50); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                 (ApplyTT
                                  (ApplyTT
                                   (PulseCore.BaseHeapSig.interp@tok uu___61)
                                   (PulseCore.BaseHeapSig.star
                                    uu___61
                                    @x0
                                    (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                                  @x4))
                                ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                (Valid
                                 ;; def=PulseCore.BaseHeapSig.fst(61,56-61,84); use=PulseCore.BaseHeapSig.fst(65,4-71,5)
                                 (ApplyTT
                                  (ApplyTT
                                   (PulseCore.BaseHeapSig.interp@tok uu___61)
                                   (PulseCore.BaseHeapSig.star
                                    uu___61
                                    (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                    @x2))
                                  @x4)))))
                             :qid @query.16)))
                          :qid @query.15))))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_508f194468553d4adf0a85dab1493a18 uu___61 @x0 @x1 @x2))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_78414783a36337f46cc390fb771bb36c uu___61 @x0 @x1 @x2))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(61,2-73,63)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Tm_refine_78414783a36337f46cc390fb771bb36c uu___61 @x0 @x1 @x2))
                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.unit)
                       ;; def=PulseCore.BaseHeapSig.fsti(63,8-63,59); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                       (implies
                        ;; def=PulseCore.BaseHeapSig.fsti(63,9-63,47); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 (PulseCore.BaseHeapSig.mem uu___61))
                           ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,46); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                           (iff
                            ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___61)
                               (PulseCore.BaseHeapSig.star
                                uu___61
                                @x0
                                (PulseCore.BaseHeapSig.star uu___61 @x1 @x2)))
                              @x8))
                            ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___61)
                               (PulseCore.BaseHeapSig.star
                                uu___61
                                (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                                @x2))
                              @x8))))
                          :qid @query.21))
                        ;; def=PulseCore.BaseHeapSig.fsti(63,52-63,58); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                        (=
                         (PulseCore.BaseHeapSig.star
                          uu___61
                          @x0
                          (PulseCore.BaseHeapSig.star uu___61 @x1 @x2))
                         (PulseCore.BaseHeapSig.star
                          uu___61
                          (PulseCore.BaseHeapSig.star uu___61 @x0 @x1)
                          @x2))))
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(73,2-73,23)
                       (ApplyTT @x3 @x7)))
                     :qid @query.20)))
                  :qid @query.19)))
               :qid @query.18)))
            :qid @query.17))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.BaseHeapSig.star_associative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap2.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap2.as_slprop (Universe Term) Term)
(declare-fun PulseCore.Heap2.heap_prop_is_affine (Universe Term) Term)
(declare-fun Tm_abs_6f14471b97cce6e7146b26934f611058 (Universe Term Term) Term)
(declare-fun Tm_abs_78ec8a5cfd41137617f79c77673ea294 (Universe Term) Term)
; _: heap -> Prims.prop
(declare-fun Tm_arrow_d226326c1fdfbeb041375effaed2be94 (Universe) Term)
(declare-fun Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7 (Universe Term) Term)
(declare-fun Tm_refine_4152576afcfafee641d8a0ae330cb9d2 (Universe Term) Term)
(declare-fun Tm_refine_7645a3b75e20e678bb5c65cd40767eac (Universe) Term)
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
; Equation for PulseCore.BaseHeapSig.as_slprop
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(8,4-8,13); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.as_slprop @u0 @x1) (PulseCore.Heap2.as_slprop @u0 @x1))
    :pattern ((PulseCore.BaseHeapSig.as_slprop @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.as_slprop))
  :named equation_PulseCore.BaseHeapSig.as_slprop))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(45,36-45,75); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.slprop @u2))
      ;; def=PulseCore.BaseHeapSig.fsti(45,45-45,74); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fsti(45,55-45,74); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
         (iff
          ;; def=PulseCore.BaseHeapSig.fsti(45,55-45,65); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fsti(45,55-45,65); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
           (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x1) @x4))
          ;; def=PulseCore.BaseHeapSig.fsti(45,71-45,74); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fsti(45,71-45,74); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
           (ApplyTT @x3 @x4))))
        :qid refinement_interpretation_Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7))
  :named refinement_interpretation_Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7))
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
;;; Fact-ids: Name PulseCore.Heap2.a_heap_prop; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(137,18-137,60); use=PulseCore.Heap2.fsti(137,18-137,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_7645a3b75e20e678bb5c65cd40767eac @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
  :named refinement_kinding_Tm_refine_7645a3b75e20e678bb5c65cd40767eac))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.as_slprop; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(8,4-8,13); use=PulseCore.BaseHeapSig.fst(8,4-8,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.BaseHeapSig.affine_mem_prop @u0))
     (HasType
      (PulseCore.BaseHeapSig.as_slprop @u0 @x1)
      (Tm_refine_3ba85c00efe59bece2ec9990b3cadeb7 @u0 @x1)))
    :pattern ((PulseCore.BaseHeapSig.as_slprop @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.as_slprop))
  :named typing_PulseCore.BaseHeapSig.as_slprop))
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
(declare-fun uu___60 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_a46a5b3e8257cd9fdec5492507c16750))
  :named @kick_partial_app_a46a5b3e8257cd9fdec5492507c16750))



(declare-fun Tm_refine_7486852ab07cc793f718e94d24b0a72f (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7486852ab07cc793f718e94d24b0a72f))
  :named refinement_kinding_Tm_refine_7486852ab07cc793f718e94d24b0a72f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
      (=
       (ApplyTT
        (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.as_slprop @u2 @x3))
        @x4)
       (ApplyTT @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7486852ab07cc793f718e94d24b0a72f))
  :named refinement_interpretation_Tm_refine_7486852ab07cc793f718e94d24b0a72f))
; haseq for Tm_refine_7486852ab07cc793f718e94d24b0a72f
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u0 @x1 @x2))))
    :qid haseqTm_refine_7486852ab07cc793f718e94d24b0a72f))
  :named haseqTm_refine_7486852ab07cc793f718e94d24b0a72f))
; x: mem -> squash (interp (as_slprop p) x == p x)
(declare-fun Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 (Universe Term) Term)
; kinding_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))
  :named kinding_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u2 @x3)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))
; interpretation_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u1 @x2))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_7486852ab07cc793f718e94d24b0a72f @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 @u1 @x2)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_da1c03575ab462e1f462e8185e6a0a56))

(declare-fun Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2b969b2ccd4509abacbd4b22e8b16695))
  :named refinement_kinding_Tm_refine_2b969b2ccd4509abacbd4b22e8b16695))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
         (=
          (ApplyTT
           (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.as_slprop @u2 @x3))
           @x4)
          (ApplyTT @x3 @x4)))
        :qid refinement_interpretation_Tm_refine_2b969b2ccd4509abacbd4b22e8b16695.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2b969b2ccd4509abacbd4b22e8b16695))
  :named refinement_interpretation_Tm_refine_2b969b2ccd4509abacbd4b22e8b16695))
; haseq for Tm_refine_2b969b2ccd4509abacbd4b22e8b16695
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 @u0 @x1))))
    :qid haseqTm_refine_2b969b2ccd4509abacbd4b22e8b16695))
  :named haseqTm_refine_2b969b2ccd4509abacbd4b22e8b16695))



; Encoding query formula : forall (p: PulseCore.BaseHeapSig.affine_mem_prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (c: PulseCore.BaseHeapSig.mem).
;             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) c == p c) ==>
;         p pure_result) ==>
;     (forall (c: PulseCore.BaseHeapSig.mem).
;         (* - Could not prove post-condition *)
;         forall (pure_result: Prims.unit).
;           ((PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) c <==> p c) <==>
;             PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) c == p c) ==>
;           PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) c == p c) /\
;     (forall (any_result:
;         (x: PulseCore.BaseHeapSig.mem
;             -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) x ==
;                   p x)))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) x == p x))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.as_slprop p) x == p x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let interp_as’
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
      (HasType @x0 (PulseCore.BaseHeapSig.affine_mem_prop uu___60))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(76,8-76,49); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (PulseCore.BaseHeapSig.mem uu___60))
                 ;; def=PulseCore.BaseHeapSig.fst(76,19-76,48); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
                 (or
                  label_2
                  ;; def=PulseCore.BaseHeapSig.fst(76,19-76,48); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___60)
                     (PulseCore.BaseHeapSig.as_slprop uu___60 @x0))
                    @x3)
                   (ApplyTT @x0 @x3))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(77,2-78,77); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (PulseCore.BaseHeapSig.mem uu___60))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.unit)
                 ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                 (iff
                  ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                  (iff
                   ;; def=PulseCore.BaseHeapSig.fst(78,47-78,71); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(78,47-78,71); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                    (ApplyTT
                     (ApplyTT
                      (PulseCore.BaseHeapSig.interp@tok uu___60)
                      (PulseCore.BaseHeapSig.as_slprop uu___60 @x0))
                     @x2))
                   ;; def=PulseCore.BaseHeapSig.fst(78,72-78,77); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                   (Valid
                    ;; def=PulseCore.BaseHeapSig.fst(78,72-78,77); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                    (ApplyTT @x0 @x2)))
                  ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=PulseCore.BaseHeapSig.fst(78,41-78,46)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___60)
                     (PulseCore.BaseHeapSig.as_slprop uu___60 @x0))
                    @x2)
                   (ApplyTT @x0 @x2))))
                ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(78,7-78,77)
                (or
                 label_3
                 ;; def=PulseCore.BaseHeapSig.fst(77,22-77,51); use=PulseCore.BaseHeapSig.fst(78,7-78,77)
                 (=
                  (ApplyTT
                   (ApplyTT
                    (PulseCore.BaseHeapSig.interp@tok uu___60)
                    (PulseCore.BaseHeapSig.as_slprop uu___60 @x0))
                   @x2)
                  (ApplyTT @x0 @x2))))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_da1c03575ab462e1f462e8185e6a0a56 uu___60 @x0))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 uu___60 @x0))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (Tm_refine_2b969b2ccd4509abacbd4b22e8b16695 uu___60 @x0))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.BaseHeapSig.fst(77,2-78,77)
                    (ApplyTT @x1 @x4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.BaseHeapSig.interp_as, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.emp (Universe) Term)
(declare-fun PulseCore.BaseHeapSig.empty_mem (Universe) Term)
(declare-fun PulseCore.Heap2.emp (Universe) Term)
(declare-fun PulseCore.Heap2.empty_heap (Universe) Term)
; Equation for PulseCore.BaseHeapSig.emp
;;; Fact-ids: Name PulseCore.BaseHeapSig.emp; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(47,4-47,7); use=PulseCore.BaseHeapSig.fsti(47,4-47,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.emp @u0) (PulseCore.Heap2.emp @u0))
    :pattern ((PulseCore.BaseHeapSig.emp @u0))
    :qid equation_PulseCore.BaseHeapSig.emp))
  :named equation_PulseCore.BaseHeapSig.emp))
; Equation for PulseCore.BaseHeapSig.empty_mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.Heap2.empty_heap @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid equation_PulseCore.BaseHeapSig.empty_mem))
  :named equation_PulseCore.BaseHeapSig.empty_mem))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.BaseHeapSig.mem @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.empty_mem))
  :named function_token_typing_PulseCore.BaseHeapSig.empty_mem))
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
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(49,4-49,14); use=PulseCore.Heap2.fsti(49,4-49,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid function_token_typing_PulseCore.Heap2.empty_heap))
  :named function_token_typing_PulseCore.Heap2.empty_heap))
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
;;; Fact-ids: Name PulseCore.BaseHeapSig.empty_mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(11,4-11,13); use=PulseCore.BaseHeapSig.fsti(11,4-11,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.empty_mem @u0) (PulseCore.BaseHeapSig.mem @u0))
    :pattern ((PulseCore.BaseHeapSig.empty_mem @u0))
    :qid typing_PulseCore.BaseHeapSig.empty_mem))
  :named typing_PulseCore.BaseHeapSig.empty_mem))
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
;;; Fact-ids: Name PulseCore.Heap2.empty_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(49,4-49,14); use=PulseCore.Heap2.fsti(49,4-49,14)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.empty_heap @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.Heap2.empty_heap @u0))
    :qid typing_PulseCore.Heap2.empty_heap))
  :named typing_PulseCore.Heap2.empty_heap))
(push) ;; push{1
; universe local constant
(declare-fun uu___43 () Universe)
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
    :qid @kick_partial_app_4344dfcbddf3bf472e648ad1e8c4a683))
  :named @kick_partial_app_4344dfcbddf3bf472e648ad1e8c4a683))
(declare-fun Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,19-81,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u0 @x1) (Tm_type (U_succ (U_unif 180))))
    :pattern
     ((HasType (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u0 @x1) (Tm_type (U_succ (U_unif 180)))))
    :qid refinement_kinding_Tm_refine_14bfbcc2a9fc6c923bde9442fde99094))
  :named refinement_kinding_Tm_refine_14bfbcc2a9fc6c923bde9442fde99094))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,19-81,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fst(81,27-81,37); use=PulseCore.BaseHeapSig.fst(81,27-81,37)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(81,27-81,37); use=PulseCore.BaseHeapSig.fst(81,27-81,37)
       (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_14bfbcc2a9fc6c923bde9442fde99094))
  :named refinement_interpretation_Tm_refine_14bfbcc2a9fc6c923bde9442fde99094))
; haseq for Tm_refine_14bfbcc2a9fc6c923bde9442fde99094
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,19-81,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 180)) (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 180)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq (U_succ (U_unif 180)) (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u0 @x1))))
    :qid haseqTm_refine_14bfbcc2a9fc6c923bde9442fde99094))
  :named haseqTm_refine_14bfbcc2a9fc6c923bde9442fde99094))







; x: h: mem{interp p h} -> squash (interp (star p emp) x)
(declare-fun Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 (Universe Term) Term)
; kinding_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))
  :named kinding_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u2 @x3)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))
; interpretation_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u1 @x2))
     (and
      ;; def=PulseCore.BaseHeapSig.fst(81,19-81,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u1)
             (PulseCore.BaseHeapSig.star @u1 @x2 (PulseCore.BaseHeapSig.emp @u1)))
            @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 @u1 @x2)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2))



(declare-fun Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))
  :named refinement_kinding_Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 @u2 @x3))
         ;; def=PulseCore.BaseHeapSig.fst(81,42-81,65); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(81,42-81,65); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
          (ApplyTT
           (ApplyTT
            (PulseCore.BaseHeapSig.interp@tok @u2)
            (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.emp @u2)))
           @x4)))
        :qid refinement_interpretation_Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))
  :named refinement_interpretation_Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))
; haseq for Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 @u0 @x1))))
    :qid haseqTm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))
  :named haseqTm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978))





(declare-fun Tm_refine_82544f20739f69ab3df3e17da9f3ca57 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(87,19-87,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u0 @x1) (Tm_type (U_succ (U_unif 210))))
    :pattern
     ((HasType (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u0 @x1) (Tm_type (U_succ (U_unif 210)))))
    :qid refinement_kinding_Tm_refine_82544f20739f69ab3df3e17da9f3ca57))
  :named refinement_kinding_Tm_refine_82544f20739f69ab3df3e17da9f3ca57))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(87,19-87,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.BaseHeapSig.mem @u2))
      ;; def=PulseCore.BaseHeapSig.fst(87,27-87,50); use=PulseCore.BaseHeapSig.fst(87,27-87,50)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fst(87,27-87,50); use=PulseCore.BaseHeapSig.fst(87,27-87,50)
       (ApplyTT
        (ApplyTT
         (PulseCore.BaseHeapSig.interp@tok @u2)
         (PulseCore.BaseHeapSig.star @u2 @x3 (PulseCore.BaseHeapSig.emp @u2)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_82544f20739f69ab3df3e17da9f3ca57))
  :named refinement_interpretation_Tm_refine_82544f20739f69ab3df3e17da9f3ca57))
; haseq for Tm_refine_82544f20739f69ab3df3e17da9f3ca57
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(87,19-87,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 210)) (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 210)) (PulseCore.BaseHeapSig.mem @u0))))
    :pattern
     ((Valid
       (Prims.hasEq (U_succ (U_unif 210)) (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u0 @x1))))
    :qid haseqTm_refine_82544f20739f69ab3df3e17da9f3ca57))
  :named haseqTm_refine_82544f20739f69ab3df3e17da9f3ca57))








; x: h: mem{interp (star p emp) h} -> squash (interp p x)
(declare-fun Tm_arrow_60d9bece9cf782f085868989915bd8b7 (Universe Term) Term)
; kinding_Tm_arrow_60d9bece9cf782f085868989915bd8b7
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_60d9bece9cf782f085868989915bd8b7))
  :named kinding_Tm_arrow_60d9bece9cf782f085868989915bd8b7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u2 @x3)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_60d9bece9cf782f085868989915bd8b7))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_60d9bece9cf782f085868989915bd8b7))
; interpretation_Tm_arrow_60d9bece9cf782f085868989915bd8b7
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u1 @x2))
     (and
      ;; def=PulseCore.BaseHeapSig.fst(87,19-87,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u1 @x2))
         (HasType
          (ApplyTT @x0 @x3)
          (Prims.squash (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u1) @x2) @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_60d9bece9cf782f085868989915bd8b7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_60d9bece9cf782f085868989915bd8b7 @u1 @x2)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_60d9bece9cf782f085868989915bd8b7))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_60d9bece9cf782f085868989915bd8b7))



(declare-fun Tm_refine_f848fddb85833677aeb1291ecaeb90dc (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f848fddb85833677aeb1291ecaeb90dc))
  :named refinement_kinding_Tm_refine_f848fddb85833677aeb1291ecaeb90dc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 @u2 @x3))
         ;; def=PulseCore.BaseHeapSig.fst(87,55-87,65); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
         (Valid
          ;; def=PulseCore.BaseHeapSig.fst(87,55-87,65); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
          (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_f848fddb85833677aeb1291ecaeb90dc.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f848fddb85833677aeb1291ecaeb90dc))
  :named refinement_interpretation_Tm_refine_f848fddb85833677aeb1291ecaeb90dc))
; haseq for Tm_refine_f848fddb85833677aeb1291ecaeb90dc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f848fddb85833677aeb1291ecaeb90dc @u0 @x1))))
    :qid haseqTm_refine_f848fddb85833677aeb1291ecaeb90dc))
  :named haseqTm_refine_f848fddb85833677aeb1291ecaeb90dc))






; Encoding query formula : forall (p: PulseCore.BaseHeapSig.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         p == PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp ==> p pure_result) ==>
;     (forall (h: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.interp p h}).
;         (* - Could not prove post-condition *)
;         forall (b: PulseCore.BaseHeapSig.mem).
;           PulseCore.BaseHeapSig.empty_mem == b ==>
;           (forall (pure_result: Prims.unit).
;               PulseCore.Heap2.disjoint h PulseCore.Heap2.empty_heap /\
;               PulseCore.Heap2.join h PulseCore.Heap2.empty_heap == h ==>
;               (forall (pure_result: Prims.unit).
;                   PulseCore.Heap2.interp PulseCore.Heap2.emp b ==>
;                   (PulseCore.BaseHeapSig.interp p h ==> PulseCore.Heap2.interp p h) /\
;                   (forall (any_result:
;                       h: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.interp p h}).
;                       h == any_result ==>
;                       PulseCore.Heap2.interp PulseCore.BaseHeapSig.emp b /\
;                       (forall (any_result: PulseCore.BaseHeapSig.mem).
;                           b == any_result ==>
;                           PulseCore.Heap2.disjoint h b /\
;                           (forall (pure_result: Prims.unit).
;                               PulseCore.Heap2.interp (PulseCore.Heap2.star p
;                                     PulseCore.BaseHeapSig.emp)
;                                 (PulseCore.Heap2.join h b) ==>
;                               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                                     PulseCore.BaseHeapSig.emp)
;                                 h)))))) /\
;     (forall (any_result:
;         (x: h: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.interp p h}
;             -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                         PulseCore.BaseHeapSig.emp)
;                     x)))
;         (any_result:
;         Prims.squash (forall (x: h: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.interp p h}).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp)
;                 x))
;         (any_result:
;         Prims.squash (forall (x: h: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.interp p h}).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp)
;                 x)).
;         (forall (h:
;             PulseCore.BaseHeapSig.mem
;               { PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp
;                   )
;                   h }).
;             (* - Could not prove post-condition *)
;             forall (pure_result: Prims.unit).
;               (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp)
;                   h <==>
;                 (exists (m0: PulseCore.BaseHeapSig.mem)
;                     (m1: PulseCore.BaseHeapSig.mem{PulseCore.BaseHeapSig.disjoint_mem m0 m1}).
;                     PulseCore.BaseHeapSig.disjoint_mem m0 m1 /\
;                     h == PulseCore.BaseHeapSig.join_mem m0 m1 /\ PulseCore.BaseHeapSig.interp p m0 /\
;                     PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp m1)) ==>
;               PulseCore.BaseHeapSig.interp p h) /\
;         (forall (any_result:
;             (
;                   x:
;                     h:
;                     PulseCore.BaseHeapSig.mem
;                       { PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                               PulseCore.BaseHeapSig.emp)
;                           h }
;                 -> Prims.squash (PulseCore.BaseHeapSig.interp p x)))
;             (any_result:
;             Prims.squash (forall (x:
;                   h:
;                   PulseCore.BaseHeapSig.mem
;                     { PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                             PulseCore.BaseHeapSig.emp)
;                         h }).
;                   PulseCore.BaseHeapSig.interp p x))
;             (any_result:
;             Prims.squash (forall (x:
;                   h:
;                   PulseCore.BaseHeapSig.mem
;                     { PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                             PulseCore.BaseHeapSig.emp)
;                         h }).
;                   PulseCore.BaseHeapSig.interp p x))
;             (pure_result: Prims.unit).
;             ((forall (c: PulseCore.BaseHeapSig.mem).
;                   PulseCore.BaseHeapSig.interp p c <==>
;                   PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.star p
;                         PulseCore.BaseHeapSig.emp)
;                     c) ==>
;               p == PulseCore.BaseHeapSig.star p PulseCore.BaseHeapSig.emp) ==>
;             p pure_result))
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
      (HasType @x0 (PulseCore.BaseHeapSig.slprop uu___43))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(80,32-80,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(80,32-80,53); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
               (= @x0 (PulseCore.BaseHeapSig.star uu___43 @x0 (PulseCore.BaseHeapSig.emp uu___43)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(81,2-90,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 uu___43 @x0))
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (PulseCore.BaseHeapSig.mem uu___43))
                 ;; def=PulseCore.BaseHeapSig.fst(82,8-82,22); use=PulseCore.BaseHeapSig.fst(82,8-82,22)
                 (= (PulseCore.BaseHeapSig.empty_mem uu___43) @x3))
                ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(83,7-83,17)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.unit)
                    ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.BaseHeapSig.fst(83,7-83,17)
                    (Valid
                     ;; def=PulseCore.Heap2.fsti(115,11-115,32); use=PulseCore.BaseHeapSig.fst(83,7-83,17)
                     (PulseCore.Heap2.disjoint uu___43 @x2 (PulseCore.Heap2.empty_heap uu___43)))
                    ;; def=PulseCore.Heap2.fsti(116,11-116,33); use=PulseCore.BaseHeapSig.fst(83,7-83,17)
                    (= (PulseCore.Heap2.join uu___43 @x2 (PulseCore.Heap2.empty_heap uu___43)) @x2))
                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(84,7-84,16)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(84,7-84,16)
                       (Valid
                        ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(84,7-84,16)
                        (PulseCore.Heap2.interp uu___43 (PulseCore.Heap2.emp uu___43) @x3)))
                      ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                      (and
                       (implies
                        ;; def=PulseCore.BaseHeapSig.fst(81,27-81,37); use=PulseCore.BaseHeapSig.fst(85,24-85,25)
                        (Valid
                         ;; def=PulseCore.BaseHeapSig.fst(81,27-81,37); use=PulseCore.BaseHeapSig.fst(85,24-85,25)
                         (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___43) @x0) @x2))
                        ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,24-85,25)
                        (or
                         label_3
                         ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,24-85,25)
                         (Valid
                          ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,24-85,25)
                          (PulseCore.Heap2.interp uu___43 @x0 @x2))))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Tm_refine_14bfbcc2a9fc6c923bde9442fde99094 uu___43 @x0))
                           ;; def=PulseCore.Heap2.fsti(292,29-292,31); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                           (= @x2 @x6))
                          ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                          (and
                           ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,26-85,28)
                           (or
                            label_4
                            ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,26-85,28)
                            (Valid
                             ;; def=PulseCore.Heap2.fsti(171,39-171,49); use=PulseCore.BaseHeapSig.fst(85,26-85,28)
                             (PulseCore.Heap2.interp uu___43 (PulseCore.BaseHeapSig.emp uu___43) @x3)))
                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 (PulseCore.BaseHeapSig.mem uu___43))
                               ;; def=PulseCore.Heap2.fsti(292,42-292,44); use=PulseCore.BaseHeapSig.fst(81,71-86,3)
                               (= @x3 @x7))
                              ;; def=Prims.fst(409,29-409,97); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                              (and
                               ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                               (or
                                label_5
                                ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                                (Valid
                                 ;; def=PulseCore.Heap2.fsti(294,16-294,30); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                                 (PulseCore.Heap2.disjoint uu___43 @x2 @x3)))
                               ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.unit)
                                   ;; def=PulseCore.Heap2.fsti(295,15-295,47); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                                   (Valid
                                    ;; def=PulseCore.Heap2.fsti(295,15-295,47); use=PulseCore.BaseHeapSig.fst(85,7-85,17)
                                    (PulseCore.Heap2.interp
                                     uu___43
                                     (PulseCore.Heap2.star
                                      uu___43
                                      @x0
                                      (PulseCore.BaseHeapSig.emp uu___43))
                                     (PulseCore.Heap2.join uu___43 @x2 @x3))))
                                  ;; def=PulseCore.BaseHeapSig.fst(81,42-81,65); use=PulseCore.BaseHeapSig.fst(85,4-85,28)
                                  (or
                                   label_6
                                   ;; def=PulseCore.BaseHeapSig.fst(81,42-81,65); use=PulseCore.BaseHeapSig.fst(85,4-85,28)
                                   (Valid
                                    ;; def=PulseCore.BaseHeapSig.fst(81,42-81,65); use=PulseCore.BaseHeapSig.fst(85,4-85,28)
                                    (ApplyTT
                                     (ApplyTT
                                      (PulseCore.BaseHeapSig.interp@tok uu___43)
                                      (PulseCore.BaseHeapSig.star
                                       uu___43
                                       @x0
                                       (PulseCore.BaseHeapSig.emp uu___43)))
                                     @x2))))
                                 :qid @query.9))))
                             :qid @query.8))))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_1eaba3b2e312b679ec88b20322fd28f2 uu___43 @x0))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 uu___43 @x0))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (Tm_refine_195f9bbe4d3ee7afdeec7fe8c3d0e978 uu___43 @x0))
                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                   (and
                    ;; def=PulseCore.BaseHeapSig.fst(81,2-90,40); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Tm_refine_82544f20739f69ab3df3e17da9f3ca57 uu___43 @x0))
                       ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 Prims.unit)
                           ;; def=PulseCore.BaseHeapSig.fsti(53,8-60,3); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                           (iff
                            ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(54,4-54,25); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___43)
                               (PulseCore.BaseHeapSig.star
                                uu___43
                                @x0
                                (PulseCore.BaseHeapSig.emp uu___43)))
                              @x5))
                            ;; def=PulseCore.BaseHeapSig.fsti(55,8-59,22); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                            (exists ((@x7 Term) (@x8 Term))
                             (! (and
                               (HasType @x7 (PulseCore.BaseHeapSig.mem uu___43))
                               (HasType @x8 (Tm_refine_1aaa1d6b5e3b2fe11c09ebd81536ef80 uu___43 @x7))
                               ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                               (Valid
                                ;; def=PulseCore.BaseHeapSig.fsti(56,10-56,28); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                                (PulseCore.BaseHeapSig.disjoint_mem uu___43 @x7 @x8))
                               ;; def=PulseCore.BaseHeapSig.fsti(57,10-57,29); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                               (= @x5 (PulseCore.BaseHeapSig.join_mem uu___43 @x7 @x8))
                               ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                               (Valid
                                ;; def=PulseCore.BaseHeapSig.fsti(58,10-58,21); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                                (ApplyTT
                                 (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___43) @x0)
                                 @x7))
                               ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                               (Valid
                                ;; def=PulseCore.BaseHeapSig.fsti(59,10-59,21); use=PulseCore.BaseHeapSig.fst(88,4-88,14)
                                (ApplyTT
                                 (ApplyTT
                                  (PulseCore.BaseHeapSig.interp@tok uu___43)
                                  (PulseCore.BaseHeapSig.emp uu___43))
                                 @x8)))
                              :qid @query.15))))
                          ;; def=PulseCore.BaseHeapSig.fst(87,55-87,65); use=PulseCore.BaseHeapSig.fst(87,71-89,3)
                          (or
                           label_7
                           ;; def=PulseCore.BaseHeapSig.fst(87,55-87,65); use=PulseCore.BaseHeapSig.fst(87,71-89,3)
                           (Valid
                            ;; def=PulseCore.BaseHeapSig.fst(87,55-87,65); use=PulseCore.BaseHeapSig.fst(87,71-89,3)
                            (ApplyTT (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___43) @x0) @x5))))
                         :qid @query.14)))
                      :qid @query.13))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Tm_arrow_60d9bece9cf782f085868989915bd8b7 uu___43 @x0))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 (Tm_refine_f848fddb85833677aeb1291ecaeb90dc uu___43 @x0))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(81,2-90,40)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 (Tm_refine_f848fddb85833677aeb1291ecaeb90dc uu___43 @x0))
                             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                             (forall ((@x8 Term))
                              (! (implies
                                (and
                                 (HasType @x8 Prims.unit)
                                 ;; def=PulseCore.BaseHeapSig.fsti(63,8-63,59); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                 (implies
                                  ;; def=PulseCore.BaseHeapSig.fsti(63,9-63,47); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (HasType @x9 (PulseCore.BaseHeapSig.mem uu___43))
                                     ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,46); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                     (iff
                                      ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                      (Valid
                                       ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                       (ApplyTT
                                        (ApplyTT (PulseCore.BaseHeapSig.interp@tok uu___43) @x0)
                                        @x9))
                                      ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                      (Valid
                                       ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                       (ApplyTT
                                        (ApplyTT
                                         (PulseCore.BaseHeapSig.interp@tok uu___43)
                                         (PulseCore.BaseHeapSig.star
                                          uu___43
                                          @x0
                                          (PulseCore.BaseHeapSig.emp uu___43)))
                                        @x9))))
                                    :qid @query.20))
                                  ;; def=PulseCore.BaseHeapSig.fsti(63,52-63,58); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                  (=
                                   @x0
                                   (PulseCore.BaseHeapSig.star
                                    uu___43
                                    @x0
                                    (PulseCore.BaseHeapSig.emp uu___43)))))
                                ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(90,2-90,23)
                                 (ApplyTT @x1 @x8)))
                               :qid @query.19)))
                            :qid @query.18)))
                         :qid @query.17)))
                      :qid @query.16))))
                  :qid @query.12)))
               :qid @query.11)))
            :qid @query.10))))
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

; QUERY ID: (PulseCore.BaseHeapSig.emp_unit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun PulseCore.BaseHeapSig.is_ghost_action (Universe Term Term) Term)
(declare-fun PulseCore.Heap.heap (Universe) Term)
(declare-fun PulseCore.Heap2.concrete (Universe Term) Term)
(declare-fun PulseCore.Heap2.upd_ghost_heap (Universe Term Term) Term)
(declare-fun Tm_refine_8baa262686831fed6a58a0a0c177b00c (Universe Term) Term)
(declare-fun Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9 (Universe Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; function token typing
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(50,4-50,8); use=PulseCore.Heap.fsti(50,4-50,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid function_token_typing_PulseCore.Heap.heap))
  :named function_token_typing_PulseCore.Heap.heap))
; haseq for Tm_refine_8baa262686831fed6a58a0a0c177b00c
;;; Fact-ids: Name PulseCore.Heap2.upd_ghost_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(45,29-45,76); use=PulseCore.Heap2.fsti(45,29-45,76)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (FStar.Ghost.erased (U_succ @u0) (PulseCore.Heap2.heap @u0)))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1))))
    :qid haseqTm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named haseqTm_refine_8baa262686831fed6a58a0a0c177b00c))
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
;;; Fact-ids: Name PulseCore.Heap2.upd_ghost_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(45,29-45,76); use=PulseCore.Heap2.fsti(45,29-45,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ @u2) (PulseCore.Heap2.heap @u2)))
      ;; def=PulseCore.Heap2.fsti(45,47-45,73); use=PulseCore.Heap2.fsti(45,47-45,73)
      (=
       (PulseCore.Heap2.concrete @u2 @x3)
       (PulseCore.Heap2.concrete
        @u2
        (FStar.Ghost.reveal (U_succ @u2) (PulseCore.Heap2.heap @u2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named refinement_interpretation_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap2.upd_ghost_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(46,4-46,31); use=PulseCore.Heap2.fsti(46,4-46,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap2.heap @u2))
      ;; def=PulseCore.Heap2.fsti(46,14-46,29); use=PulseCore.Heap2.fsti(46,14-46,29)
      (= @x1 (FStar.Ghost.reveal (U_succ @u2) (PulseCore.Heap2.heap @u2) @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9))
  :named refinement_interpretation_Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap2.upd_ghost_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(45,29-45,76); use=PulseCore.Heap2.fsti(45,29-45,76)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
  :named refinement_kinding_Tm_refine_8baa262686831fed6a58a0a0c177b00c))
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
;;; Fact-ids: Name PulseCore.Heap2.upd_ghost_heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(45,4-45,18); use=PulseCore.Heap2.fsti(45,4-45,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap2.heap @u0))
      (HasType @x2 (Tm_refine_8baa262686831fed6a58a0a0c177b00c @u0 @x1)))
     (HasType
      (PulseCore.Heap2.upd_ghost_heap @u0 @x1 @x2)
      (Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9 @u0 @x2)))
    :pattern ((PulseCore.Heap2.upd_ghost_heap @u0 @x1 @x2))
    :qid typing_PulseCore.Heap2.upd_ghost_heap))
  :named typing_PulseCore.Heap2.upd_ghost_heap))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_37279001e3002ffba8e684c4c20aa01a (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(73,30-73,77); use=PulseCore.BaseHeapSig.fsti(73,30-73,77)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_37279001e3002ffba8e684c4c20aa01a))
  :named refinement_kinding_Tm_refine_37279001e3002ffba8e684c4c20aa01a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(73,30-73,77); use=PulseCore.BaseHeapSig.fsti(73,30-73,77)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased (U_succ @u2) (PulseCore.BaseHeapSig.mem @u2)))
      ;; def=PulseCore.BaseHeapSig.fsti(73,53-73,74); use=PulseCore.BaseHeapSig.fsti(73,53-73,74)
      (Valid
       ;; def=PulseCore.BaseHeapSig.fsti(73,53-73,74); use=PulseCore.BaseHeapSig.fsti(73,53-73,74)
       (PulseCore.BaseHeapSig.is_ghost_action
        @u2
        @x3
        (FStar.Ghost.reveal (U_succ @u2) (PulseCore.BaseHeapSig.mem @u2) @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_37279001e3002ffba8e684c4c20aa01a))
  :named refinement_interpretation_Tm_refine_37279001e3002ffba8e684c4c20aa01a))
; haseq for Tm_refine_37279001e3002ffba8e684c4c20aa01a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(73,30-73,77); use=PulseCore.BaseHeapSig.fsti(73,30-73,77)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u0 @x1)))
     (Valid
      (Prims.hasEq (U_succ @u0) (FStar.Ghost.erased (U_succ @u0) (PulseCore.BaseHeapSig.mem @u0)))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_37279001e3002ffba8e684c4c20aa01a @u0 @x1))))
    :qid haseqTm_refine_37279001e3002ffba8e684c4c20aa01a))
  :named haseqTm_refine_37279001e3002ffba8e684c4c20aa01a))


; Encoding query formula : forall (m0: PulseCore.BaseHeapSig.mem)
;   (m1: FStar.Ghost.erased PulseCore.BaseHeapSig.mem {PulseCore.BaseHeapSig.is_ghost_action m0 m1}).
;   (* - Could not prove post-condition *)
;   (PulseCore.BaseHeapSig.is_ghost_action m0 m1 ==>
;     PulseCore.Heap2.concrete m0 == PulseCore.Heap2.concrete m1) /\
;   (forall (any_result:
;       m1: FStar.Ghost.erased PulseCore.BaseHeapSig.mem {PulseCore.BaseHeapSig.is_ghost_action m0 m1})
;     .
;       m1 == any_result ==>
;       (forall (any_result: h2: PulseCore.Heap2.heap{h2 == m1}).
;           PulseCore.Heap2.upd_ghost_heap m0 m1 == any_result ==>
;           PulseCore.Heap2.upd_ghost_heap m0 m1 == m1 ==> PulseCore.Heap2.upd_ghost_heap m0 m1 == m1)
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let update_ghost’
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
       (HasType @x0 (PulseCore.BaseHeapSig.mem a))
       (HasType @x1 (Tm_refine_37279001e3002ffba8e684c4c20aa01a a @x0)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
      (and
       (implies
        ;; def=PulseCore.BaseHeapSig.fsti(73,53-73,74); use=PulseCore.BaseHeapSig.fsti(75,23-75,25)
        (Valid
         ;; def=PulseCore.BaseHeapSig.fsti(73,53-73,74); use=PulseCore.BaseHeapSig.fsti(75,23-75,25)
         (PulseCore.BaseHeapSig.is_ghost_action
          a
          @x0
          (FStar.Ghost.reveal (U_succ a) (PulseCore.BaseHeapSig.mem a) @x1)))
        ;; def=PulseCore.Heap2.fsti(45,47-45,73); use=PulseCore.BaseHeapSig.fsti(75,23-75,25)
        (or
         label_1
         ;; def=PulseCore.Heap2.fsti(45,47-45,73); use=PulseCore.BaseHeapSig.fsti(75,23-75,25)
         (=
          (PulseCore.Heap2.concrete a @x0)
          (PulseCore.Heap2.concrete a (FStar.Ghost.reveal (U_succ a) (PulseCore.Heap2.heap a) @x1)))))
       ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_37279001e3002ffba8e684c4c20aa01a a @x0))
           ;; def=PulseCore.Heap2.fsti(45,30-45,32); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
           (= @x1 @x2))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_refine_ccb30a43e44919d9aa59dd6647ae93d9 a @x1))
              ;; def=PulseCore.BaseHeapSig.fsti(74,2-75,25); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
              (= (PulseCore.Heap2.upd_ghost_heap a @x0 @x1) @x3)
              ;; def=PulseCore.Heap2.fsti(46,14-46,29); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
              (=
               (PulseCore.Heap2.upd_ghost_heap a @x0 @x1)
               (FStar.Ghost.reveal (U_succ a) (PulseCore.Heap2.heap a) @x1)))
             ;; def=PulseCore.BaseHeapSig.fsti(74,14-74,28); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
             (or
              label_2
              ;; def=PulseCore.BaseHeapSig.fsti(74,14-74,28); use=PulseCore.BaseHeapSig.fsti(75,2-75,25)
              (=
               (PulseCore.Heap2.upd_ghost_heap a @x0 @x1)
               (FStar.Ghost.reveal (U_succ a) (PulseCore.BaseHeapSig.mem a) @x1))))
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

; QUERY ID: (PulseCore.BaseHeapSig.update_ghost, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.BaseHeapSig.pure (Universe Term) Term)
(declare-fun Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 (Universe Term) Term)
; Equation for PulseCore.BaseHeapSig.pure
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,4-13,8); use=PulseCore.BaseHeapSig.fst(13,4-13,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.BaseHeapSig.pure @u0 @x1)
     (PulseCore.BaseHeapSig.as_slprop @u0 (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u0 @x1)))
    :pattern ((PulseCore.BaseHeapSig.pure @u0 @x1))
    :qid equation_PulseCore.BaseHeapSig.pure))
  :named equation_PulseCore.BaseHeapSig.pure))
; interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,10-13,11); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u1 @x2) @x0) @x2)
    :pattern ((ApplyTT (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
  :named interpretation_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,4-13,8); use=PulseCore.BaseHeapSig.fst(13,4-13,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.BaseHeapSig.pure @u0 @x1) (PulseCore.BaseHeapSig.slprop @u0)))
    :pattern ((PulseCore.BaseHeapSig.pure @u0 @x1))
    :qid typing_PulseCore.BaseHeapSig.pure))
  :named typing_PulseCore.BaseHeapSig.pure))
; typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629
;;; Fact-ids: Name PulseCore.BaseHeapSig.pure; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(13,10-13,11); use=PulseCore.BaseHeapSig.fst(13,48-13,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u0 @x1)
     (Tm_arrow_d7596da2852b346f595f5c8f942306cb @u0))
    :pattern ((Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629 @u0 @x1))
    :qid typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
  :named typing_Tm_abs_4a3d3375f8289fad6bc7b6c10ae57629))
(push) ;; push{1
; universe local constant
(declare-fun uu___43 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_4344dfcbddf3bf472e648ad1e8c4a683))
  :named @kick_partial_app_4344dfcbddf3bf472e648ad1e8c4a683))



(declare-fun Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
  :named refinement_kinding_Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
      (iff
       ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
        (ApplyTT
         (ApplyTT
          (PulseCore.BaseHeapSig.interp@tok @u2)
          (PulseCore.BaseHeapSig.pure @u2 Prims.l_True))
         @x3))
       ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
       (Valid
        ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
        (ApplyTT
         (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.emp @u2))
         @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
  :named refinement_interpretation_Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
; haseq for Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u0 @x1))))
    :qid haseqTm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
  :named haseqTm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7))
; x: mem -> squash (interp (pure l_True) x <==> interp emp x)
(declare-fun Tm_arrow_e74f0bc52dffe85256a5d894ee22517a (Universe) Term)
; kinding_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))
  :named kinding_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u2)))
    :qid PulseCore.BaseHeapSig_pre_typing_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))
  :named PulseCore.BaseHeapSig_pre_typing_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))
; interpretation_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u1))
     (and
      ;; def=PulseCore.BaseHeapSig.fsti(41,5-41,12); use=PulseCore.BaseHeapSig.fsti(41,5-41,12)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.BaseHeapSig.mem @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_f3dffe1c00fb17e78db3bf7d8ee0e5e7 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a @u1)))
    :qid PulseCore.BaseHeapSig_interpretation_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))
  :named PulseCore.BaseHeapSig_interpretation_Tm_arrow_e74f0bc52dffe85256a5d894ee22517a))


(declare-fun Tm_refine_38f6f73faa0803c990ea15ba55fe1391 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_38f6f73faa0803c990ea15ba55fe1391))
  :named refinement_kinding_Tm_refine_38f6f73faa0803c990ea15ba55fe1391))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.BaseHeapSig.mem @u2))
         ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
         (iff
          ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
           (ApplyTT
            (ApplyTT
             (PulseCore.BaseHeapSig.interp@tok @u2)
             (PulseCore.BaseHeapSig.pure @u2 Prims.l_True))
            @x3))
          ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
          (Valid
           ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
           (ApplyTT
            (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u2) (PulseCore.BaseHeapSig.emp @u2))
            @x3))))
        :qid refinement_interpretation_Tm_refine_38f6f73faa0803c990ea15ba55fe1391.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u2)))
    :qid refinement_interpretation_Tm_refine_38f6f73faa0803c990ea15ba55fe1391))
  :named refinement_interpretation_Tm_refine_38f6f73faa0803c990ea15ba55fe1391))
; haseq for Tm_refine_38f6f73faa0803c990ea15ba55fe1391
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 @u0))))
    :qid haseqTm_refine_38f6f73faa0803c990ea15ba55fe1391))
  :named haseqTm_refine_38f6f73faa0803c990ea15ba55fe1391))





; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.BaseHeapSig.pure Prims.l_True == PulseCore.BaseHeapSig.emp ==> p pure_result) ==>
;     (forall (h: PulseCore.BaseHeapSig.mem).
;         (* - Could not prove post-condition *)
;         forall (pure_result: Prims.unit).
;           PulseCore.Heap2.interp PulseCore.Heap2.emp h ==>
;           (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure Prims.l_True) h <==>
;             PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp h)) /\
;     (forall (any_result:
;         (x: PulseCore.BaseHeapSig.mem
;             -> Prims.squash (PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure Prims.l_True)
;                     x <==>
;                   PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp x)))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure Prims.l_True) x <==>
;               PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp x))
;         (any_result:
;         Prims.squash (forall (x: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure Prims.l_True) x <==>
;               PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp x))
;         (pure_result: Prims.unit).
;         ((forall (c: PulseCore.BaseHeapSig.mem).
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure Prims.l_True) c <==>
;               PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp c) ==>
;           PulseCore.BaseHeapSig.pure Prims.l_True == PulseCore.BaseHeapSig.emp) ==>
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
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(91,29-91,51); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(91,29-91,51); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
               (=
                (PulseCore.BaseHeapSig.pure uu___43 Prims.l_True)
                (PulseCore.BaseHeapSig.emp uu___43))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
         (and
          ;; def=PulseCore.BaseHeapSig.fst(92,2-93,43); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (PulseCore.BaseHeapSig.mem uu___43))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(92,73-92,82)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.unit)
                 ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(92,73-92,82)
                 (Valid
                  ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(92,73-92,82)
                  (PulseCore.Heap2.interp uu___43 (PulseCore.Heap2.emp uu___43) @x2)))
                ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                (or
                 label_3
                 ;; def=PulseCore.BaseHeapSig.fst(92,22-92,64); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                 (iff
                  ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fst(92,22-92,46); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___43)
                     (PulseCore.BaseHeapSig.pure uu___43 Prims.l_True))
                    @x2))
                  ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fst(92,52-92,64); use=PulseCore.BaseHeapSig.fst(92,70-92,84)
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___43)
                     (PulseCore.BaseHeapSig.emp uu___43))
                    @x2)))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (Tm_arrow_e74f0bc52dffe85256a5d894ee22517a uu___43))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 uu___43))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.BaseHeapSig.fst(92,2-93,43)
                (forall ((@x4 Term))
                 (! (implies
                   (HasType @x4 (Tm_refine_38f6f73faa0803c990ea15ba55fe1391 uu___43))
                   ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.unit)
                       ;; def=PulseCore.BaseHeapSig.fsti(63,8-63,59); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                       (implies
                        ;; def=PulseCore.BaseHeapSig.fsti(63,9-63,47); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                        (forall ((@x6 Term))
                         (! (implies
                           (HasType @x6 (PulseCore.BaseHeapSig.mem uu___43))
                           ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,46); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                           (iff
                            ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,20-63,30); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___43)
                               (PulseCore.BaseHeapSig.pure uu___43 Prims.l_True))
                              @x6))
                            ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                            (Valid
                             ;; def=PulseCore.BaseHeapSig.fsti(63,36-63,46); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.BaseHeapSig.interp@tok uu___43)
                               (PulseCore.BaseHeapSig.emp uu___43))
                              @x6))))
                          :qid @query.9))
                        ;; def=PulseCore.BaseHeapSig.fsti(63,52-63,58); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                        (=
                         (PulseCore.BaseHeapSig.pure uu___43 Prims.l_True)
                         (PulseCore.BaseHeapSig.emp uu___43))))
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(93,2-93,23)
                       (ApplyTT @x1 @x5)))
                     :qid @query.8)))
                  :qid @query.7)))
               :qid @query.6)))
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

; QUERY ID: (PulseCore.BaseHeapSig.pure_true_emp, 1)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_606645d7c2cb15dae4e7ea490556a4a9))
  :named @kick_partial_app_606645d7c2cb15dae4e7ea490556a4a9))
; Encoding query formula : forall (h: PulseCore.BaseHeapSig.mem).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.BaseHeapSig.interp PulseCore.BaseHeapSig.emp h ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap2.interp PulseCore.Heap2.emp h ==> p pure_result)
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
      (HasType @x0 (PulseCore.BaseHeapSig.mem uu___37))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(94,30-94,44); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(94,30-94,44); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
               (Valid
                ;; def=PulseCore.BaseHeapSig.fst(94,30-94,44); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
                (ApplyTT
                 (ApplyTT
                  (PulseCore.BaseHeapSig.interp@tok uu___37)
                  (PulseCore.BaseHeapSig.emp uu___37))
                 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(94,50-94,59)
             (Valid
              ;; def=PulseCore.Heap2.fsti(219,10-219,24); use=PulseCore.BaseHeapSig.fst(94,50-94,59)
              (PulseCore.Heap2.interp uu___37 (PulseCore.Heap2.emp uu___37) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(94,47-94,61)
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

; QUERY ID: (PulseCore.BaseHeapSig.intro_emp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap2.pure (Universe Term) Term)
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.pure; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(327,4-327,8); use=PulseCore.Heap2.fsti(327,4-327,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.prop)
     (HasType (PulseCore.Heap2.pure @u0 @x1) (PulseCore.Heap2.slprop @u0)))
    :pattern ((PulseCore.Heap2.pure @u0 @x1))
    :qid typing_PulseCore.Heap2.pure))
  :named typing_PulseCore.Heap2.pure))
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.BaseHeapSig.interp @u0 @x1) (ApplyTT (PulseCore.BaseHeapSig.interp@tok @u0) @x1))
    :pattern ((PulseCore.BaseHeapSig.interp @u0 @x1))
    :qid @kick_partial_app_97d0cd6690b2cb5e22c6d7558b290ed4))
  :named @kick_partial_app_97d0cd6690b2cb5e22c6d7558b290ed4))


; Encoding query formula : forall (p: Prims.prop) (c: PulseCore.BaseHeapSig.mem).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure p) c == p ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (PulseCore.Heap2.interp (PulseCore.Heap2.pure p) c <==> p) ==>
;         (forall (pure_result: Prims.unit).
;             ((PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure p) c <==> p) <==>
;               PulseCore.BaseHeapSig.interp (PulseCore.BaseHeapSig.pure p) c == p) ==>
;             p pure_result))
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (PulseCore.BaseHeapSig.mem uu___48)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.BaseHeapSig.fst(95,41-95,65); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
              (or
               label_2
               ;; def=PulseCore.BaseHeapSig.fst(95,41-95,65); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
               (=
                (ApplyTT
                 (ApplyTT
                  (PulseCore.BaseHeapSig.interp@tok uu___48)
                  (PulseCore.BaseHeapSig.pure uu___48 @x0))
                 @x1)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,2-96,77)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(96,5-96,16)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=PulseCore.Heap2.fsti(335,11-335,37); use=PulseCore.BaseHeapSig.fst(96,5-96,16)
             (iff
              ;; def=PulseCore.Heap2.fsti(335,12-335,29); use=PulseCore.BaseHeapSig.fst(96,5-96,16)
              (Valid
               ;; def=PulseCore.Heap2.fsti(335,12-335,29); use=PulseCore.BaseHeapSig.fst(96,5-96,16)
               (PulseCore.Heap2.interp uu___48 (PulseCore.Heap2.pure uu___48 @x0) @x1))
              ;; def=PulseCore.BaseHeapSig.fst(95,17-95,18); use=PulseCore.BaseHeapSig.fst(96,17-96,18)
              (Valid
               ;; def=PulseCore.BaseHeapSig.fst(95,17-95,18); use=PulseCore.BaseHeapSig.fst(96,17-96,18)
               @x0)))
            ;; def=Prims.fst(409,36-409,97); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.unit)
                ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                (iff
                 ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                 (iff
                  ;; def=PulseCore.BaseHeapSig.fst(96,56-96,75); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fst(96,56-96,75); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                   (ApplyTT
                    (ApplyTT
                     (PulseCore.BaseHeapSig.interp@tok uu___48)
                     (PulseCore.BaseHeapSig.pure uu___48 @x0))
                    @x1))
                  ;; def=PulseCore.BaseHeapSig.fst(95,17-95,18); use=PulseCore.BaseHeapSig.fst(96,76-96,77)
                  (Valid
                   ;; def=PulseCore.BaseHeapSig.fst(95,17-95,18); use=PulseCore.BaseHeapSig.fst(96,76-96,77)
                   @x0))
                 ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                 (=
                  (ApplyTT
                   (ApplyTT
                    (PulseCore.BaseHeapSig.interp@tok uu___48)
                    (PulseCore.BaseHeapSig.pure uu___48 @x0))
                   @x1)
                  @x0)))
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.BaseHeapSig.fst(96,50-96,55)
                (ApplyTT @x2 @x4)))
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

; QUERY ID: (PulseCore.BaseHeapSig.pure_interp, 1)
; STATUS: unsat
