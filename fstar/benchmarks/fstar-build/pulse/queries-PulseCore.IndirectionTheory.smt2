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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
(declare-fun uu___162 () Universe)
; universe local constant
(declare-fun uu___163 () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(22,59-22,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named refinement_kinding_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(22,59-22,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(22,59-22,71)
      (= (ApplyTT @x3 @x4) (ApplyTT @x5 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named refinement_interpretation_Tm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; haseq for Tm_refine_34fef43756ab57e6ad8f1f5355159dd0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(22,59-22,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_34fef43756ab57e6ad8f1f5355159dd0))
  :named haseqTm_refine_34fef43756ab57e6ad8f1f5355159dd0))
; x: t -> squash (f x == g x)
(declare-fun Tm_arrow_6430c358b45af4936355046c0fa37915 (Term Universe Term Term Universe) Term)
; kinding_Tm_arrow_6430c358b45af4936355046c0fa37915
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,11-22,71); use=PulseCore.IndirectionTheory.fst(22,47-22,71)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4))
    :pattern
     ((HasType (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4)))
    :qid kinding_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named kinding_Tm_arrow_6430c358b45af4936355046c0fa37915))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,11-22,71); use=PulseCore.IndirectionTheory.fst(22,47-22,71)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x2 @u3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x2 @u3 @x4 @x5 @u6)))
    :qid PulseCore.IndirectionTheory_pre_typing_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named PulseCore.IndirectionTheory_pre_typing_Tm_arrow_6430c358b45af4936355046c0fa37915))
; interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,11-22,71); use=PulseCore.IndirectionTheory.fst(22,47-22,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(22,11-22,71); use=PulseCore.IndirectionTheory.fst(22,47-22,71)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (Tm_refine_34fef43756ab57e6ad8f1f5355159dd0 @u2 @x3 @x6 @x4)))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x1 @u2 @x3 @x4 @u5)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_6430c358b45af4936355046c0fa37915))
(declare-fun Tm_refine_e72a6ff6d53a395a6494040d27bfb239 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named refinement_kinding_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=PulseCore.IndirectionTheory.fst(23,22-23,32); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
         (= (ApplyTT @x5 @x7) (ApplyTT @x6 @x7)))
        :qid refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named refinement_interpretation_Tm_refine_e72a6ff6d53a395a6494040d27bfb239))
; haseq for Tm_refine_e72a6ff6d53a395a6494040d27bfb239
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e72a6ff6d53a395a6494040d27bfb239))
  :named haseqTm_refine_e72a6ff6d53a395a6494040d27bfb239))

; Encoding query formula : forall (t: Type)
;   (s: (_: t -> Type))
;   (f: FStar.FunctionalExtensionality.restricted_t t s)
;   (g: FStar.FunctionalExtensionality.restricted_t t s)
;   (h: (x: t -> Prims.squash (f x == g x))).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (forall (x: t). f x == g x))
;     (any_result: Prims.squash (forall (x: t). f x == g x))
;     (pure_result: Prims.unit).
;     (FStar.FunctionalExtensionality.feq f g <==>
;       FStar.FunctionalExtensionality.on_domain t f == FStar.FunctionalExtensionality.on_domain t g) ==>
;     f == g
; Context: While encoding a query
; While typechecking the top-level declaration ‘let f_ext’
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
       (HasType @x0 (Tm_type uu___162))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___163 uu___162))
       (HasType @x2 (FStar.FunctionalExtensionality.restricted_t uu___162 uu___163 @x0 @x1))
       (HasType @x3 (FStar.FunctionalExtensionality.restricted_t uu___162 uu___163 @x0 @x1))
       (HasType @x4 (Tm_arrow_6430c358b45af4936355046c0fa37915 @x0 uu___163 @x2 @x3 uu___162)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 uu___162 uu___163 @x0 @x2 @x3))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(23,2-23,65)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 (Tm_refine_e72a6ff6d53a395a6494040d27bfb239 uu___162 uu___163 @x0 @x2 @x3))
            ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheory.fst(23,43-23,57)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=PulseCore.IndirectionTheory.fst(23,43-23,57)
                (iff
                 ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=PulseCore.IndirectionTheory.fst(23,43-23,57)
                 (Valid
                  ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=PulseCore.IndirectionTheory.fst(23,43-23,57)
                  (FStar.FunctionalExtensionality.feq uu___162 uu___163 @x0 @x1 @x2 @x3))
                 ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=PulseCore.IndirectionTheory.fst(23,43-23,57)
                 (=
                  (FStar.FunctionalExtensionality.on_domain uu___162 uu___163 @x0 @x1 @x2)
                  (FStar.FunctionalExtensionality.on_domain uu___162 uu___163 @x0 @x1 @x3))))
               ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(23,43-23,65)
               (or
                label_1
                ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(23,43-23,65)
                (= @x2 @x3)))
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

; QUERY ID: (PulseCore.IndirectionTheory.f_ext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.IndirectionTheory.Mkfunctor (Universe Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@f (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap_id (Term) Term)
(declare-fun
 PulseCore.IndirectionTheory.compose
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; Constructor
(declare-fun PulseCore.IndirectionTheory.functor (Universe Term) Term)
; token
(declare-fun PulseCore.IndirectionTheory.functor@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.id (Universe Term) Term)
(declare-fun PulseCore.IndirectionTheory.irred_true (Dummy_sort) Term)
(declare-fun Tm_abs_02546a65dbe76eb32e48ce8f2f760bad (Term Universe) Term)
(declare-fun Tm_abs_5a3faa86d9217d131d7445e3120e3d25 (Term Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_78979cd36e79961f7359eeabf6474cfa (Term Universe) Term)
(declare-fun Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b (Term Universe Universe Term) Term)
; a: Type -> x: f a -> squash (fmap id == id)
(declare-fun Tm_arrow_4bf0a631e6491f25079bbdeed29184ea (Universe Term Term) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; _: a -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; _: a -> b
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; a: Type -> b: Type -> c: Type -> b2c: (_: b -> c) -> a2b: (_: a -> b)   -> squash (compose (fmap b2c) (fmap a2b) == fmap (compose b2c a2b))
(declare-fun Tm_arrow_c9aec3290f0eea723b37d367bf73b34d (Universe Term Term) Term)
; x: a -> a
(declare-fun Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 (Universe Term) Term)
; _: Type -> Type
(declare-fun Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a (Universe) Term)
(declare-fun Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 (Universe Term Term Term) Term)
(declare-fun
 Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-PulseCore.IndirectionTheory.Mkfunctor ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 161)
  (=
   __@x0
   (PulseCore.IndirectionTheory.Mkfunctor
    (PulseCore.IndirectionTheory.Mkfunctor_@0 __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@f __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_id __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp __@x0)))))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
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
; interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type (U_succ @u1))) (HasType @x5 (ApplyTT @x2 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u1 @x3 @x4 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
; interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1)))
          (HasType @x7 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x5 @x6 @u1))
          (HasType @x8 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x4 @x5 @u1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)
          (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u1 @x2 @x4 @x5 @x6 @x3 @x7 @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.2))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type (U_succ @u1))) (HasType @x5 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.3))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.4))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1)))
          (HasType @x7 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x5 @x6 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
; interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x1))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type (U_succ @u1)))
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x3 @x4 @u1))
          (HasType @x6 (ApplyTT @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (ApplyTT @x2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.2))
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type (U_succ @u1))) (HasType @x4 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.3))
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type (U_succ @u1)))
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x3 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
; interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type (U_succ @u1)))
         (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 161 (Term_constr_id (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
  :named constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 138 (Term_constr_id (PulseCore.IndirectionTheory.functor @u0 @x1)))
    :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
    :qid constructor_distinct_PulseCore.IndirectionTheory.functor))
  :named constructor_distinct_PulseCore.IndirectionTheory.functor))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x6 @x3))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x6 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x6)))
    :qid data_elim_PulseCore.IndirectionTheory.Mkfunctor))
  :named data_elim_PulseCore.IndirectionTheory.Mkfunctor))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3)))
     (HasTypeFuel
      @u0
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x2)))
    :qid data_typing_intro_PulseCore.IndirectionTheory.Mkfunctor@tok))
  :named data_typing_intro_PulseCore.IndirectionTheory.Mkfunctor@tok))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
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
; Equation for PulseCore.IndirectionTheory.compose
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      @u2
      @x3
      (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u0 @x5)
      (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x3 @x5 @u0 @u2 @x6 @x7)))
    :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_PulseCore.IndirectionTheory.compose))
  :named equation_PulseCore.IndirectionTheory.compose))
; Equation for PulseCore.IndirectionTheory.id
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.id @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      @u0
      @x1
      (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u0)
      (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u0)))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid equation_PulseCore.IndirectionTheory.id))
  :named equation_PulseCore.IndirectionTheory.id))
; fresh token
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe))
   (! (= 139 (Term_constr_id (PulseCore.IndirectionTheory.functor@tok @u0)))
    :pattern ((PulseCore.IndirectionTheory.functor@tok @u0))
    :qid fresh_token_PulseCore.IndirectionTheory.functor@tok))
  :named fresh_token_PulseCore.IndirectionTheory.functor@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.IndirectionTheory.functor @u2 @x3))
     (and
      (is-PulseCore.IndirectionTheory.Mkfunctor @x1)
      (= @u2 (PulseCore.IndirectionTheory.Mkfunctor_@0 @x1))
      (= @x3 (PulseCore.IndirectionTheory.Mkfunctor_@f @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.IndirectionTheory.functor @u2 @x3)))
    :qid fuel_guarded_inversion_PulseCore.IndirectionTheory.functor))
  :named fuel_guarded_inversion_PulseCore.IndirectionTheory.functor))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named haseqTm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; haseq for Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named haseqTm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
   (Valid (Prims.hasEq U_zero Prims.bool)))
  :named haseqTm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
; interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,38-21,39); use=PulseCore.IndirectionTheory.fsti(21,43-21,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0))
    :qid interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,76-20,83); use=PulseCore.IndirectionTheory.fsti(20,76-20,83)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (ApplyTT @x5 (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
; interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(21,15-21,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0))
    :qid interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
  :named interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
; interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! (and
   ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
   (forall ((@u0 Universe))
    (! (IsTotFun (PulseCore.IndirectionTheory.functor@tok @u0))
     :pattern ((PulseCore.IndirectionTheory.functor@tok @u0))
     :qid kinding_PulseCore.IndirectionTheory.functor@tok))
   ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType (PulseCore.IndirectionTheory.functor @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
     :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
     :qid kinding_PulseCore.IndirectionTheory.functor@tok.1)))
  :named kinding_PulseCore.IndirectionTheory.functor@tok))
; kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
  :named kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type (U_succ @u2)))
    :pattern
     ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type (U_succ @u2))))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
  :named kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
; kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u0 @x1) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
  :named kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
; kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
  :named kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@0
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @u0)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@0))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@f
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@f))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@f))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap_id
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_id))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_id))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
      (=
       (ApplyTT (ApplyTT (ApplyTT @x3 @x4) @x4) (PulseCore.IndirectionTheory.id (U_succ @u2) @x4))
       (PulseCore.IndirectionTheory.id (U_succ @u2) (ApplyTT @x5 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named refinement_interpretation_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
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
      (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (ApplyTT @x3 @x4)
        (ApplyTT @x3 @x5)
        (ApplyTT @x3 @x6)
        (ApplyTT (ApplyTT (ApplyTT @x7 @x5) @x6) @x8)
        (ApplyTT (ApplyTT (ApplyTT @x7 @x4) @x5) @x9))
       (ApplyTT
        (ApplyTT (ApplyTT @x7 @x4) @x6)
        (PulseCore.IndirectionTheory.compose
         (U_succ @u2)
         (U_succ @u2)
         (U_succ @u2)
         @x4
         @x5
         @x6
         @x8
         @x9)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named refinement_interpretation_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(25,29-25,38); use=PulseCore.IndirectionTheory.fst(25,29-25,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1)
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.IndirectionTheory.fst(25,29-25,30); use=PulseCore.IndirectionTheory.fst(25,36-25,37)
      (BoxBool_proj_0 @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
    :qid refinement_interpretation_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
  :named refinement_interpretation_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named refinement_kinding_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named refinement_kinding_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! (HasType Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x6)))
    :qid subterm_ordering_PulseCore.IndirectionTheory.Mkfunctor))
  :named subterm_ordering_PulseCore.IndirectionTheory.Mkfunctor))
; name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (PulseCore.IndirectionTheory.functor@tok @u0) @x1)
     (PulseCore.IndirectionTheory.functor @u0 @x1))
    :pattern ((ApplyTT (PulseCore.IndirectionTheory.functor@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
    :qid token_correspondence_PulseCore.IndirectionTheory.functor@tok))
  :named token_correspondence_PulseCore.IndirectionTheory.functor@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u0 @u1)))
     (HasType
      (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.FunctionalExtensionality.restricted_t
       @u0
       @u2
       @x3
       (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u0 @x5))))
    :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_PulseCore.IndirectionTheory.compose))
  :named typing_PulseCore.IndirectionTheory.compose))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (PulseCore.IndirectionTheory.id @u0 @x1)
      (FStar.FunctionalExtensionality.restricted_t
       @u0
       @u0
       @x1
       (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u0))))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid typing_PulseCore.IndirectionTheory.id))
  :named typing_PulseCore.IndirectionTheory.id))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(25,16-25,26); use=PulseCore.IndirectionTheory.fst(25,16-25,26)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (PulseCore.IndirectionTheory.irred_true @u0)
     Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1)
    :pattern ((PulseCore.IndirectionTheory.irred_true @u0))
    :qid typing_PulseCore.IndirectionTheory.irred_true))
  :named typing_PulseCore.IndirectionTheory.irred_true))
; typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,38-21,39); use=PulseCore.IndirectionTheory.fsti(21,43-21,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1)
     (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1))
    :pattern ((Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1))
    :qid typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,76-20,83); use=PulseCore.IndirectionTheory.fsti(20,76-20,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
; typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(21,15-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x0 @u1)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_78979cd36e79961f7359eeabf6474cfa @x0 @u1))
    :qid typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
  :named typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
; typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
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
(declare-fun uu___194 () Universe)
; f : _: Type -> Type (_: Type -> Type)
(declare-fun x_7809a715117deaff86f6c8e8a56dbe2a_1 () Term)

; binder_x_7809a715117deaff86f6c8e8a56dbe2a_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_7809a715117deaff86f6c8e8a56dbe2a_1
   (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a uu___194))
  :named binder_x_7809a715117deaff86f6c8e8a56dbe2a_1))
; ff : PulseCore.IndirectionTheory.functor f (PulseCore.IndirectionTheory.functor f)
(declare-fun x_4804e9a092ecc0a34a8a3f89a2a1a129_2 () Term)
; binder_x_4804e9a092ecc0a34a8a3f89a2a1a129_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_4804e9a092ecc0a34a8a3f89a2a1a129_2
   (PulseCore.IndirectionTheory.functor uu___194 x_7809a715117deaff86f6c8e8a56dbe2a_1))
  :named binder_x_4804e9a092ecc0a34a8a3f89a2a1a129_2))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_3 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_3 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_3))

(declare-fun Tm_refine_58273bc1cdb350c2388bb84bd49c67dc (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58273bc1cdb350c2388bb84bd49c67dc))
  :named refinement_kinding_Tm_refine_58273bc1cdb350c2388bb84bd49c67dc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
      ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
      (or
       ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
       (Valid
        ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
        (Prims.precedes
         (U_succ (U_succ @u2))
         (U_succ (U_succ @u2))
         (PulseCore.IndirectionTheory.functor @u2 @x3)
         (PulseCore.IndirectionTheory.functor @u2 x_7809a715117deaff86f6c8e8a56dbe2a_1)
         @x4
         x_4804e9a092ecc0a34a8a3f89a2a1a129_2))
       ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
       (and
        ;; def=PulseCore.IndirectionTheory.fst(27,15-27,17); use=PulseCore.IndirectionTheory.fst(27,15-27,17)
        (Valid
         ;; def=PulseCore.IndirectionTheory.fst(27,15-27,17); use=PulseCore.IndirectionTheory.fst(27,15-27,17)
         (Prims.op_Equals_Equals_Equals
          (U_succ (U_succ @u2))
          (PulseCore.IndirectionTheory.functor @u2 @x3)
          (PulseCore.IndirectionTheory.functor @u2 x_7809a715117deaff86f6c8e8a56dbe2a_1)
          @x4
          x_4804e9a092ecc0a34a8a3f89a2a1a129_2))
        ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
        (Valid
         ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_58273bc1cdb350c2388bb84bd49c67dc))
  :named refinement_interpretation_Tm_refine_58273bc1cdb350c2388bb84bd49c67dc))
; haseq for Tm_refine_58273bc1cdb350c2388bb84bd49c67dc
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,15-28,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u0 @x1 @x2))))
    :qid haseqTm_refine_58273bc1cdb350c2388bb84bd49c67dc))
  :named haseqTm_refine_58273bc1cdb350c2388bb84bd49c67dc))
(declare-fun PulseCore.IndirectionTheory.k_ (Universe Term Term Term) Term)


; ff: functor f -> _: _: nat{ff << ff \/ ff === ff /\ _ << n} -> Type
(declare-fun Tm_arrow_908915f3cdcf92e41294627e03023137 (Universe) Term)
; kinding_Tm_arrow_908915f3cdcf92e41294627e03023137
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_908915f3cdcf92e41294627e03023137 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_908915f3cdcf92e41294627e03023137 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_908915f3cdcf92e41294627e03023137))
  :named kinding_Tm_arrow_908915f3cdcf92e41294627e03023137))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_908915f3cdcf92e41294627e03023137 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_908915f3cdcf92e41294627e03023137 @u2)))
    :qid PulseCore.IndirectionTheory_pre_typing_Tm_arrow_908915f3cdcf92e41294627e03023137))
  :named PulseCore.IndirectionTheory_pre_typing_Tm_arrow_908915f3cdcf92e41294627e03023137))
; interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_908915f3cdcf92e41294627e03023137 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137.2))
      ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(27,12-28,82)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_908915f3cdcf92e41294627e03023137 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_908915f3cdcf92e41294627e03023137))
(declare-fun PulseCore.IndirectionTheory.k_@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2) @x3)
       (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2) @x3))
      :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2 @x3))
      :qid token_correspondence_PulseCore.IndirectionTheory.k_.1))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.k_))
  :named token_correspondence_PulseCore.IndirectionTheory.k_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.k_@tok @u0)
     (Tm_arrow_908915f3cdcf92e41294627e03023137 @u0))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.k_))
  :named function_token_typing_PulseCore.IndirectionTheory.k_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (Tm_refine_58273bc1cdb350c2388bb84bd49c67dc @u0 @x1 @x2)))
     (HasType (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.IndirectionTheory.k_))
  :named typing_PulseCore.IndirectionTheory.k_))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Type).
;   (forall (x: Type). {:pattern Prims.guard_free (k x)} k x) ==>
;   (PulseCore.IndirectionTheory.irred_true == true ==>
;     (forall (m: Prims.nat). m < n ==> ff << ff \/ m << n)) /\
;   (~(PulseCore.IndirectionTheory.irred_true = true) ==>
;     (forall (b: Prims.bool). PulseCore.IndirectionTheory.irred_true == b ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec k'’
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
       (HasType @x0 (Prims.pure_post (U_succ (U_succ uu___194)) (Tm_type (U_succ uu___194))))
       ;; def=Prims.fst(368,29-368,90); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(355,2-355,39); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
      (and
       (implies
        ;; def=PulseCore.IndirectionTheory.fst(28,14-28,24); use=PulseCore.IndirectionTheory.fst(28,14-28,24)
        (= (PulseCore.IndirectionTheory.irred_true Dummy_value) (BoxBool true))
        ;; def=PulseCore.IndirectionTheory.fst(28,44-28,51); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.nat)
            ;; def=PulseCore.IndirectionTheory.fst(19,59-19,62); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
            (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_3)))
           ;; def=PulseCore.IndirectionTheory.fst(27,15-28,82); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
           (or
            label_1
            ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
            (Valid
             ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
             (Prims.precedes
              (U_succ (U_succ uu___194))
              (U_succ (U_succ uu___194))
              (PulseCore.IndirectionTheory.functor uu___194 x_7809a715117deaff86f6c8e8a56dbe2a_1)
              (PulseCore.IndirectionTheory.functor uu___194 x_7809a715117deaff86f6c8e8a56dbe2a_1)
              x_4804e9a092ecc0a34a8a3f89a2a1a129_2
              x_4804e9a092ecc0a34a8a3f89a2a1a129_2))
            ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
            (Valid
             ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,44-28,51)
             (Prims.precedes
              U_zero
              U_zero
              Prims.nat
              Prims.nat
              @x1
              x_bb4e1c9af0265270f8e7a5f250f730e2_3))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
        (not
         ;; def=PulseCore.IndirectionTheory.fst(28,14-28,24); use=PulseCore.IndirectionTheory.fst(28,14-28,24)
         (= (PulseCore.IndirectionTheory.irred_true Dummy_value) (BoxBool true)))
        ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.bool)
            ;; def=PulseCore.IndirectionTheory.fst(28,14-28,82); use=PulseCore.IndirectionTheory.fst(28,14-28,82)
            (= (PulseCore.IndirectionTheory.irred_true Dummy_value) @x1))
           label_2)
          :qid @query.3)))))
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

; QUERY ID: (PulseCore.IndirectionTheory.k', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.IndirectionTheory.k_ (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.IndirectionTheory.k_.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.k_@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.pred_ (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_4624ff425b5710fe3df90857b1c077c0 (Universe Term Term Fuel) Term)
(declare-fun Tm_abs_4add5313efd0b22d4655cbc26833eb36 (Term Universe Term) Term)
(declare-fun Tm_abs_af12566233365596cbbb68741a8c760a (Term Term Universe) Term)
; n: nat -> Type
(declare-fun Tm_arrow_171ec88eb85789a6bb0303bde38bca65 (Universe) Term)
; m: nat{m < n} -> Type
(declare-fun Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 (Term Universe) Term)
; _: knot_t m -> Type0
(declare-fun Tm_arrow_66d46c412881a321ab111cc4ebc43737 (Term Term Universe) Term)
; ff: functor f -> _: nat -> Type
(declare-fun Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 (Universe) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (PulseCore.IndirectionTheory.k_.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @fuel_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (PulseCore.IndirectionTheory.k_.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.nat) (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
; interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_type (U_succ @u2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
; interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (ApplyTT @x1 @x2)) (HasType (ApplyTT @x0 @x4) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x1 @x2 @u3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
; interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
; Equation for PulseCore.IndirectionTheory.pred'
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,4-19,9); use=PulseCore.IndirectionTheory.fst(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4)
     (FStar.FunctionalExtensionality.restricted_t
      U_zero
      (U_succ @u0)
      (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x3)
      (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x3 @u0 @x4)))
    :pattern ((PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.pred_))
  :named equation_PulseCore.IndirectionTheory.pred_))
; Equation for fuel-instrumented recursive function: PulseCore.IndirectionTheory.k'
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
     (=
      (PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u0)))
    :weight 0
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named equation_with_fuel_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.k_@tok @u0)
     (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.k_))
  :named function_token_typing_PulseCore.IndirectionTheory.k_))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
; interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Fuel))
   (! (=
     (ApplyTT (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u4) @x0)
     (let ((@lb5 (PulseCore.IndirectionTheory.irred_true Dummy_value)))
      (ite
       (= @lb5 (BoxBool true))
       (ApplyTT
        @x2
        (PulseCore.IndirectionTheory.pred_
         @u1
         @x2
         @x3
         @x0
         (PulseCore.IndirectionTheory.k_.fuel_instrumented @u4 @u1 @x2 @x3)))
       (Tm_type @u1))))
    :pattern ((ApplyTT (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u4) @x0))
    :qid interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
  :named interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
; interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,55); use=PulseCore.IndirectionTheory.fst(20,38-20,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x1 @u2 @x3) @x0)
     (FStar.FunctionalExtensionality.restricted_t
      (U_succ @u2)
      U_zero
      (ApplyTT @x3 @x0)
      (Tm_abs_af12566233365596cbbb68741a8c760a @x3 @x0 @u2)))
    :pattern ((ApplyTT (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
  :named interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
; interpretation_Tm_abs_af12566233365596cbbb68741a8c760a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fst(20,47-20,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (= (ApplyTT (Tm_abs_af12566233365596cbbb68741a8c760a @x1 @x2 @u3) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_af12566233365596cbbb68741a8c760a @x1 @x2 @u3) @x0))
    :qid interpretation_Tm_abs_af12566233365596cbbb68741a8c760a))
  :named interpretation_Tm_abs_af12566233365596cbbb68741a8c760a))
; kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
  :named kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
; kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1) (Tm_type (U_succ (U_succ @u1))))
    :pattern
     ((HasType (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1) (Tm_type (U_succ (U_succ @u1)))))
    :qid kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
  :named kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
; kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2) (Tm_type (U_succ @u2)))
    :pattern
     ((HasType (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2) (Tm_type (U_succ @u2))))
    :qid kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
  :named kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
; kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
  :named kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2)
       (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
      :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.IndirectionTheory.k_.1))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.k_))
  :named token_correspondence_PulseCore.IndirectionTheory.k_))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
     (HasType
      (PulseCore.IndirectionTheory.k_.fuel_instrumented @u0 @u1 @x2 @x3)
      (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named token_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType
      (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
      (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0)))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.k_))
  :named typing_PulseCore.IndirectionTheory.k_))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,4-19,9); use=PulseCore.IndirectionTheory.fst(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x3 @u0)))
     (HasType (PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.pred_))
  :named typing_PulseCore.IndirectionTheory.pred_))
; typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Fuel))
   (! (HasType
     (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u0 @x1 @x2 @u3)
     (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0))
    :pattern ((Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u0 @x1 @x2 @u3))
    :qid typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
  :named typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
; typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,55); use=PulseCore.IndirectionTheory.fst(20,38-20,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x0 @u1 @x2)
     (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1))
    :pattern ((Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x0 @u1 @x2))
    :qid typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
  :named typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
; typing_Tm_abs_af12566233365596cbbb68741a8c760a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fst(20,47-20,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_abs_af12566233365596cbbb68741a8c760a @x0 @x1 @u2)
     (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2))
    :pattern ((Tm_abs_af12566233365596cbbb68741a8c760a @x0 @x1 @u2))
    :qid typing_Tm_abs_af12566233365596cbbb68741a8c760a))
  :named typing_Tm_abs_af12566233365596cbbb68741a8c760a))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
  :named @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
; Encoding query formula : forall (f: (_: Type -> Type)) (ff: PulseCore.IndirectionTheory.functor f) (n: Prims.nat).
;   (* - Could not prove post-condition *)
;   PulseCore.IndirectionTheory.k' ff n ==
;   f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let k'_eq’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 Prims.nat))
      ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(30,89-30,91)
      (or
       label_1
       ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(30,89-30,91)
       (=
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok a) @x0) @x1) @x2)
        (ApplyTT
         @x0
         (PulseCore.IndirectionTheory.pred_ a @x0 @x1 @x2 (PulseCore.IndirectionTheory.k_ a @x0 @x1))))))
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

; QUERY ID: (PulseCore.IndirectionTheory.k'_eq, 1)
; STATUS: unsat
