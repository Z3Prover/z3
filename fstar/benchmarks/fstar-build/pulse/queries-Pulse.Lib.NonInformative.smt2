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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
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
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.Ghost.erased Prims.unit). (* - Could not prove post-condition *) () == _
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let non_informative_unit’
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
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.unit))
      ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(6,21-6,23)
      (or
       label_1
       ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(6,21-6,23)
       (= Tm_unit (FStar.Ghost.reveal U_zero Prims.unit @x0))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_unit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.elift1 (Universe Universe Term Term Term Term) Term)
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
(declare-fun FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok (Universe Universe) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Constructor
(declare-fun Pulse.Lib.NonInformative.Mknon_informative (Universe Term Term) Term)
; Projector
(declare-fun Pulse.Lib.NonInformative.Mknon_informative_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.NonInformative.Mknon_informative_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.NonInformative.Mknon_informative_@reveal (Term) Term)
(declare-fun
 Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal
 (Universe Term Term)
 Term)
(declare-fun Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok (Universe) Term)
; Constructor
(declare-fun Pulse.Lib.NonInformative.non_informative (Universe Term) Term)
; token
(declare-fun Pulse.Lib.NonInformative.non_informative@tok (Universe) Term)
(declare-fun Pulse.Lib.NonInformative.revealer (Universe Term) Term)
; x: erased a -> y: a{y == x}
(declare-fun Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee (Universe Term) Term)
; projectee: non_informative a -> revealer a
(declare-fun Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70 (Universe) Term)
; projectee: 'a & 'b -> 'b
(declare-fun Tm_arrow_6d7ae0a4bb02086b34337d781c1db671 (Universe Universe) Term)
; projectee: 'a & 'b -> 'a
(declare-fun Tm_arrow_ce39e16b8bf09895882542d44037788d (Universe Universe) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_37ed707eeb0d0fde28cb9d3143523264 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c44afbc8478fb2022900a843438c93f5 (Universe Term Term) Term)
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
(define-fun is-Pulse.Lib.NonInformative.Mknon_informative ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (Pulse.Lib.NonInformative.Mknon_informative
    (Pulse.Lib.NonInformative.Mknon_informative_@0 __@x0)
    (Pulse.Lib.NonInformative.Mknon_informative_@a __@x0)
    (Pulse.Lib.NonInformative.Mknon_informative_@reveal __@x0)))))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.Ghost_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d7ae0a4bb02086b34337d781c1db671 @u1 @u2))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671.2))
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d7ae0a4bb02086b34337d781c1db671 @u1 @u2)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_6d7ae0a4bb02086b34337d781c1db671))
; interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.2))
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
; interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u1 @x2))
     (and
      ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u1 @x2)))
    :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
  :named Pulse.Lib.NonInformative_interpretation_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
; interpretation_Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70
;;; Fact-ids: Name Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-9,21); use=Pulse.Lib.NonInformative.fsti(8,6-9,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70 @u1))
     (and
      ;; def=Pulse.Lib.NonInformative.fsti(8,6-9,21); use=Pulse.Lib.NonInformative.fsti(8,6-9,21)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.NonInformative.non_informative @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Pulse.Lib.NonInformative.revealer @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.NonInformative.fsti(8,6-9,21); use=Pulse.Lib.NonInformative.fsti(8,6-9,21)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70 @u1)))
    :qid Pulse.Lib.NonInformative_interpretation_Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70))
  :named Pulse.Lib.NonInformative_interpretation_Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 116 (Term_constr_id (Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
    :qid constructor_distinct_Pulse.Lib.NonInformative.Mknon_informative))
  :named constructor_distinct_Pulse.Lib.NonInformative.Mknon_informative))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 109 (Term_constr_id (Pulse.Lib.NonInformative.non_informative @u0 @x1)))
    :pattern ((Pulse.Lib.NonInformative.non_informative @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.NonInformative.non_informative))
  :named constructor_distinct_Pulse.Lib.NonInformative.non_informative))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
      (Pulse.Lib.NonInformative.non_informative @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Pulse.Lib.NonInformative.revealer @u1 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
       (Pulse.Lib.NonInformative.non_informative @u1 @x4)))
    :qid data_elim_Pulse.Lib.NonInformative.Mknon_informative))
  :named data_elim_Pulse.Lib.NonInformative.Mknon_informative))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Pulse.Lib.NonInformative.revealer @u1 @x2)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
      (Pulse.Lib.NonInformative.non_informative @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
       (Pulse.Lib.NonInformative.non_informative @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.NonInformative.Mknon_informative@tok))
  :named data_typing_intro_Pulse.Lib.NonInformative.Mknon_informative@tok))
; Equation for Pulse.Lib.NonInformative.revealer
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(5,5-5,13); use=Pulse.Lib.NonInformative.fsti(5,5-5,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.NonInformative.revealer @u0 @x1)
     (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1))
    :pattern ((Pulse.Lib.NonInformative.revealer @u0 @x1))
    :qid equation_Pulse.Lib.NonInformative.revealer))
  :named equation_Pulse.Lib.NonInformative.revealer))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe))
   (! (= 110 (Term_constr_id (Pulse.Lib.NonInformative.non_informative@tok @u0)))
    :pattern ((Pulse.Lib.NonInformative.non_informative@tok @u0))
    :qid fresh_token_Pulse.Lib.NonInformative.non_informative@tok))
  :named fresh_token_Pulse.Lib.NonInformative.non_informative@tok))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.NonInformative.non_informative @u2 @x3))
     (and
      (is-Pulse.Lib.NonInformative.Mknon_informative @x1)
      (= @u2 (Pulse.Lib.NonInformative.Mknon_informative_@0 @x1))
      (= @x3 (Pulse.Lib.NonInformative.Mknon_informative_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.NonInformative.non_informative @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Lib.NonInformative.non_informative))
  :named fuel_guarded_inversion_Pulse.Lib.NonInformative.non_informative))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1)
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1)
     (Tm_arrow_6d7ae0a4bb02086b34337d781c1db671 @u0 @u1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
; function token typing
;;; Fact-ids: Name Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(9,2-9,8); use=Pulse.Lib.NonInformative.fsti(9,2-9,8)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0)
     (Tm_arrow_3e592e71aee31bb1cba6e6ef329ebd70 @u0))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0))
    :qid function_token_typing_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
  :named function_token_typing_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! (and
   ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Lib.NonInformative.non_informative@tok @u0))
     :pattern ((Pulse.Lib.NonInformative.non_informative@tok @u0))
     :qid kinding_Pulse.Lib.NonInformative.non_informative@tok))
   ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (Pulse.Lib.NonInformative.non_informative @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Lib.NonInformative.non_informative @u0 @x1))
     :qid kinding_Pulse.Lib.NonInformative.non_informative@tok.1)))
  :named kinding_Pulse.Lib.NonInformative.non_informative@tok))
; kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,4-6,52); use=Pulse.Lib.NonInformative.fsti(6,4-6,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
  :named kinding_Tm_arrow_16640e5005dbd174d8b445a2b23bd0ee))
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(84,13-84,17); use=FStar.Ghost.fsti(84,30-84,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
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
; Projector equation
;;; Fact-ids: Name Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(9,2-9,8); use=Pulse.Lib.NonInformative.fsti(9,2-9,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (Pulse.Lib.NonInformative.Mknon_informative_@reveal @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid proj_equation_Pulse.Lib.NonInformative.Mknon_informative_@reveal))
  :named proj_equation_Pulse.Lib.NonInformative.Mknon_informative_@reveal))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.Mknon_informative_@0
      (Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
     @u0)
    :pattern ((Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@0))
  :named projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.Mknon_informative_@a
      (Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
     @x1)
    :pattern ((Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@a))
  :named projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.Mknon_informative_@reveal
      (Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
     @x2)
    :pattern ((Pulse.Lib.NonInformative.Mknon_informative @u0 @x1 @x2))
    :qid projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@reveal))
  :named projection_inverse_Pulse.Lib.NonInformative.Mknon_informative_@reveal))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(85,10-85,50); use=FStar.Ghost.fsti(85,10-85,50)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_37ed707eeb0d0fde28cb9d3143523264 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased @u2 @x4))
      ;; def=FStar.Ghost.fsti(85,24-85,48); use=FStar.Ghost.fsti(85,24-85,48)
      (= (FStar.Ghost.reveal @u2 @x4 @x1) (ApplyTT @x5 (FStar.Ghost.reveal @u3 @x6 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_37ed707eeb0d0fde28cb9d3143523264 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_37ed707eeb0d0fde28cb9d3143523264))
  :named refinement_interpretation_Tm_refine_37ed707eeb0d0fde28cb9d3143523264))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,26-6,52); use=Pulse.Lib.NonInformative.fsti(6,26-6,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fsti(6,31-6,50)
      (= @x1 (FStar.Ghost.reveal @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c44afbc8478fb2022900a843438c93f5))
  :named refinement_interpretation_Tm_refine_c44afbc8478fb2022900a843438c93f5))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(85,10-85,50); use=FStar.Ghost.fsti(85,10-85,50)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_37ed707eeb0d0fde28cb9d3143523264 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_37ed707eeb0d0fde28cb9d3143523264 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_37ed707eeb0d0fde28cb9d3143523264))
  :named refinement_kinding_Tm_refine_37ed707eeb0d0fde28cb9d3143523264))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(6,26-6,52); use=Pulse.Lib.NonInformative.fsti(6,26-6,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c44afbc8478fb2022900a843438c93f5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c44afbc8478fb2022900a843438c93f5))
  :named refinement_kinding_Tm_refine_c44afbc8478fb2022900a843438c93f5))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
      (Pulse.Lib.NonInformative.non_informative @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.NonInformative.Mknon_informative @u1 @x2 @x3)
       (Pulse.Lib.NonInformative.non_informative @u1 @x4)))
    :qid subterm_ordering_Pulse.Lib.NonInformative.Mknon_informative))
  :named subterm_ordering_Pulse.Lib.NonInformative.Mknon_informative))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(9,2-9,8); use=Pulse.Lib.NonInformative.fsti(9,2-9,8)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.NonInformative.fsti(9,2-9,8); use=Pulse.Lib.NonInformative.fsti(9,2-9,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT
        (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
        @x2)
       (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
      :pattern
       ((ApplyTT
         (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
         @x2))
      :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal.1))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0))
    :qid token_correspondence_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
  :named token_correspondence_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative; Namespace Pulse.Lib.NonInformative; Name Pulse.Lib.NonInformative.Mknon_informative; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(8,6-8,21); use=Pulse.Lib.NonInformative.fsti(8,6-8,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (Pulse.Lib.NonInformative.non_informative@tok @u0) @x1)
     (Pulse.Lib.NonInformative.non_informative @u0 @x1))
    :pattern ((ApplyTT (Pulse.Lib.NonInformative.non_informative@tok @u0) @x1))
    :pattern ((Pulse.Lib.NonInformative.non_informative @u0 @x1))
    :qid token_correspondence_Pulse.Lib.NonInformative.non_informative@tok))
  :named token_correspondence_Pulse.Lib.NonInformative.non_informative@tok))
; free var typing
;;; Fact-ids: Name FStar.Ghost.elift1; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(84,4-84,10); use=FStar.Ghost.fsti(84,4-84,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Ghost.erased @u0 @x2)))
     (HasType
      (FStar.Ghost.elift1 @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_refine_37ed707eeb0d0fde28cb9d3143523264 @u1 @u0 @x3 @x4 @x2 @x5)))
    :pattern ((FStar.Ghost.elift1 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Ghost.elift1))
  :named typing_FStar.Ghost.elift1))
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(9,2-9,8); use=Pulse.Lib.NonInformative.fsti(9,2-9,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.NonInformative.non_informative @u0 @x1)))
     (HasType
      (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
      (Pulse.Lib.NonInformative.revealer @u0 @x1)))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid typing_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
  :named typing_Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal))
; free var typing
;;; Fact-ids: Name Pulse.Lib.NonInformative.revealer; Namespace Pulse.Lib.NonInformative
(assert
 (! ;; def=Pulse.Lib.NonInformative.fsti(5,5-5,13); use=Pulse.Lib.NonInformative.fsti(5,5-5,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.NonInformative.revealer @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.NonInformative.revealer @u0 @x1))
    :qid typing_Pulse.Lib.NonInformative.revealer))
  :named typing_Pulse.Lib.NonInformative.revealer))
(push) ;; push{1
; universe local constant
(declare-fun uu___24 () Universe)
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_4caa3e8a1c68d3a3b650976ab40cef63))
  :named @kick_partial_app_4caa3e8a1c68d3a3b650976ab40cef63))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_cd04e71a9db9b79a3f13e84d26de19b4))
  :named @kick_partial_app_cd04e71a9db9b79a3f13e84d26de19b4))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_6c7309ae7f3fb91cf8067413d117978f))
  :named @kick_partial_app_6c7309ae7f3fb91cf8067413d117978f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_39bf61328e7dea854be8c38403ea7c74))
  :named @kick_partial_app_39bf61328e7dea854be8c38403ea7c74))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a)
;   (d2: Pulse.Lib.NonInformative.non_informative b).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b ==>
;     (forall (p: FStar.Ghost.erased (a & b)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple2?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple2?._2 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple2’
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
       (HasType @x0 (Tm_type uu___24))
       (HasType @x1 (Tm_type uu___25))
       (HasType @x2 (Pulse.Lib.NonInformative.non_informative uu___24 @x0))
       (HasType @x3 (Pulse.Lib.NonInformative.non_informative uu___25 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(32,2-33,64)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___24 uu___25)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(32,2-33,64)
          (= @x4 (FStar.Pervasives.Native.tuple2 uu___24 uu___25 @x0 @x1)))
         ;; def=Pulse.Lib.NonInformative.fst(32,2-33,64); use=Pulse.Lib.NonInformative.fst(32,2-33,64)
         (forall ((@x5 Term))
          (! (implies
            (HasType
             @x5
             (FStar.Ghost.erased
              (U_max uu___24 uu___25)
              (FStar.Pervasives.Native.tuple2 uu___24 uu___25 @x0 @x1)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(32,21-33,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(32,21-33,62)
             (=
              (FStar.Pervasives.Native.Mktuple2
               uu___24
               uu___25
               @x0
               @x1
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___24)
                  @x0)
                 @x2)
                (FStar.Ghost.elift1
                 (U_max uu___24 uu___25)
                 uu___24
                 (FStar.Pervasives.Native.tuple2 uu___24 uu___25 @x0 @x1)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1@tok uu___24 uu___25)
                   @x0)
                  @x1)
                 @x5))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___25)
                  @x1)
                 @x3)
                (FStar.Ghost.elift1
                 (U_max uu___24 uu___25)
                 uu___25
                 (FStar.Pervasives.Native.tuple2 uu___24 uu___25 @x0 @x1)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2@tok uu___24 uu___25)
                   @x0)
                  @x1)
                 @x5)))
              (FStar.Ghost.reveal
               (U_max uu___24 uu___25)
               (FStar.Pervasives.Native.tuple2 uu___24 uu___25 @x0 @x1)
               @x5))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 FStar.Pervasives.Native.__proj__Mktuple3__item___1
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok
 (Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___2
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok
 (Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___3
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok
 (Universe Universe Universe)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c -> 'a
(declare-fun Tm_arrow_7886d4bf0805847b6e4384762032381d (Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c -> 'c
(declare-fun Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf (Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c -> 'b
(declare-fun Tm_arrow_b91652e1238e8204a97b37955c86087b (Universe Universe Universe) Term)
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
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple2; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_2cbc96e08143b048e67046037dabe5fd))
  :named @kick_partial_app_2cbc96e08143b048e67046037dabe5fd))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple2; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_922e555a4e478ce2e8ff55e2852ed329))
  :named @kick_partial_app_922e555a4e478ce2e8ff55e2852ed329))
; interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7886d4bf0805847b6e4384762032381d @u1 @u2 @u3))
     (and
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d.2))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d.3))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7886d4bf0805847b6e4384762032381d @u1 @u2 @u3)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_7886d4bf0805847b6e4384762032381d))
; interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf @u1 @u2 @u3))
     (and
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x6))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf.2))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf.3))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf @u1 @u2 @u3)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf))
; interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b91652e1238e8204a97b37955c86087b @u1 @u2 @u3))
     (and
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x5))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b.2))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b.3))
      ;; def=FStar.Pervasives.Native.fst(60,12-60,33); use=FStar.Pervasives.Native.fst(60,12-60,33)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b91652e1238e8204a97b37955c86087b @u1 @u2 @u3)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_b91652e1238e8204a97b37955c86087b))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2)
     (Tm_arrow_7886d4bf0805847b6e4384762032381d @u0 @u1 @u2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2)
     (Tm_arrow_b91652e1238e8204a97b37955c86087b @u0 @u1 @u2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2)
     (Tm_arrow_887a0bcc2dab0d8ed2438853f3364baf @u0 @u1 @u2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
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
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_1 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_2 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_3 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2) @x3)
          @x4)
         @x5)
        @x6)
       (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2) @x3)
          @x4)
         @x5)
        @x6)
       (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2) @x3)
          @x4)
         @x5)
        @x6)
       (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2) @x3)
           @x4)
          @x5)
         @x6))
      :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___3.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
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
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
; universe local constant
(declare-fun uu___35 () Universe)
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok @u0 @u1 @u2) @x3)
        @x4)
       @x5)
      @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_8015d4e01796c380fbea16bc4cdd5ff9))
  :named @kick_partial_app_8015d4e01796c380fbea16bc4cdd5ff9))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_b6019462339cfafe801b7d49f655470c))
  :named @kick_partial_app_b6019462339cfafe801b7d49f655470c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok @u0 @u1 @u2) @x3)
        @x4)
       @x5)
      @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_bc4e8a1192544c24dd15ec5752942223))
  :named @kick_partial_app_bc4e8a1192544c24dd15ec5752942223))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_afee1b60d0a563ef88944b7b18637414))
  :named @kick_partial_app_afee1b60d0a563ef88944b7b18637414))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok @u0 @u1 @u2) @x3)
        @x4)
       @x5)
      @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_81ed46d9ca4fdbc32631ad3ef1197896))
  :named @kick_partial_app_81ed46d9ca4fdbc32631ad3ef1197896))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_aa5aaca0edf7afadcbc668c68ad174e5))
  :named @kick_partial_app_aa5aaca0edf7afadcbc668c68ad174e5))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a)
;   (d2: Pulse.Lib.NonInformative.non_informative b)
;   (d3: Pulse.Lib.NonInformative.non_informative c).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b & c ==>
;     (forall (p: FStar.Ghost.erased (a & b & c)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple3?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple3?._2 p),
;         d3.reveal (FStar.Ghost.elift1 Mktuple3?._3 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple3’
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
       (HasType @x0 (Tm_type uu___34))
       (HasType @x1 (Tm_type uu___35))
       (HasType @x2 (Tm_type uu___36))
       (HasType @x3 (Pulse.Lib.NonInformative.non_informative uu___34 @x0))
       (HasType @x4 (Pulse.Lib.NonInformative.non_informative uu___35 @x1))
       (HasType @x5 (Pulse.Lib.NonInformative.non_informative uu___36 @x2)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(42,2-44,64)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max (U_max uu___34 uu___36) uu___35)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(42,2-44,64)
          (= @x6 (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)))
         ;; def=Pulse.Lib.NonInformative.fst(42,2-44,64); use=Pulse.Lib.NonInformative.fst(42,2-44,64)
         (forall ((@x7 Term))
          (! (implies
            (HasType
             @x7
             (FStar.Ghost.erased
              (U_max (U_max uu___34 uu___36) uu___35)
              (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(42,21-44,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(42,21-44,62)
             (=
              (FStar.Pervasives.Native.Mktuple3
               uu___34
               uu___35
               uu___36
               @x0
               @x1
               @x2
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___34)
                  @x0)
                 @x3)
                (FStar.Ghost.elift1
                 (U_max (U_max uu___34 uu___36) uu___35)
                 uu___34
                 (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Pervasives.Native.__proj__Mktuple3__item___1@tok uu___34 uu___35 uu___36)
                    @x0)
                   @x1)
                  @x2)
                 @x7))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___35)
                  @x1)
                 @x4)
                (FStar.Ghost.elift1
                 (U_max (U_max uu___34 uu___36) uu___35)
                 uu___35
                 (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Pervasives.Native.__proj__Mktuple3__item___2@tok uu___34 uu___35 uu___36)
                    @x0)
                   @x1)
                  @x2)
                 @x7))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___36)
                  @x2)
                 @x5)
                (FStar.Ghost.elift1
                 (U_max (U_max uu___34 uu___36) uu___35)
                 uu___36
                 (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)
                 @x2
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.Pervasives.Native.__proj__Mktuple3__item___3@tok uu___34 uu___35 uu___36)
                    @x0)
                   @x1)
                  @x2)
                 @x7)))
              (FStar.Ghost.reveal
               (U_max (U_max uu___34 uu___36) uu___35)
               (FStar.Pervasives.Native.tuple3 uu___34 uu___35 uu___36 @x0 @x1 @x2)
               @x7))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple4
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple4_@_d (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___1
 (Universe Universe Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok
 (Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___2
 (Universe Universe Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok
 (Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___3
 (Universe Universe Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok
 (Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___4
 (Universe Universe Universe Universe Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok
 (Universe Universe Universe Universe)
 Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple4
 (Universe Universe Universe Universe Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple4@tok (Universe Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c & 'd -> 'a
(declare-fun Tm_arrow_0c790a51c144d4dc90e225079d5b50fa (Universe Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c & 'd -> 'c
(declare-fun Tm_arrow_add3e9307e0a7ca9c5a46437f441149c (Universe Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c & 'd -> 'b
(declare-fun Tm_arrow_afeff7b396e043a151ef5569e10c9635 (Universe Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c & 'd -> 'd
(declare-fun Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6 (Universe Universe Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple4 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 172)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple4
    (FStar.Pervasives.Native.Mktuple4_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple4_@_4 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple3; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_569edbebf1a7572375defef185623385))
  :named @kick_partial_app_569edbebf1a7572375defef185623385))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple3; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_b0b56b1470f69445e99edba08d85105b))
  :named @kick_partial_app_b0b56b1470f69445e99edba08d85105b))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple3; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_fda013866615810abac10f5ad73f996a))
  :named @kick_partial_app_fda013866615810abac10f5ad73f996a))
; interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0c790a51c144d4dc90e225079d5b50fa @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x5))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa.2))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa.3))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)) (HasType @x7 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa.4))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0c790a51c144d4dc90e225079d5b50fa @u1 @u2 @u3 @u4)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_0c790a51c144d4dc90e225079d5b50fa))
; interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_add3e9307e0a7ca9c5a46437f441149c @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x7))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c.2))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c.3))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)) (HasType @x7 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c.4))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_add3e9307e0a7ca9c5a46437f441149c @u1 @u2 @u3 @u4)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_add3e9307e0a7ca9c5a46437f441149c))
; interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_afeff7b396e043a151ef5569e10c9635 @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x6))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635.2))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635.3))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)) (HasType @x7 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635.4))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_afeff7b396e043a151ef5569e10c9635 @u1 @u2 @u3 @u4)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_afeff7b396e043a151ef5569e10c9635))
; interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6 @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x8))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6.2))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6.3))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)) (HasType @x7 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6.4))
      ;; def=FStar.Pervasives.Native.fst(62,12-62,36); use=FStar.Pervasives.Native.fst(62,12-62,36)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6 @u1 @u2 @u3 @u4)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     172
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple4))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple4))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (= 165 (Term_constr_id (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple4))
  :named constructor_distinct_FStar.Pervasives.Native.tuple4))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (HasTypeFuel @u0 @x13 (Tm_type @u1))
      (HasTypeFuel @u0 @x14 (Tm_type @u2))
      (HasTypeFuel @u0 @x15 (Tm_type @u3))
      (HasTypeFuel @u0 @x16 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x13)
      (HasTypeFuel @u0 @x10 @x14)
      (HasTypeFuel @u0 @x11 @x15)
      (HasTypeFuel @u0 @x12 @x16)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple4))
  :named data_elim_FStar.Pervasives.Native.Mktuple4))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (Tm_type @u2))
      (HasTypeFuel @u0 @x7 (Tm_type @u3))
      (HasTypeFuel @u0 @x8 (Tm_type @u4))
      (HasTypeFuel @u0 @x9 @x5)
      (HasTypeFuel @u0 @x10 @x6)
      (HasTypeFuel @u0 @x11 @x7)
      (HasTypeFuel @u0 @x12 @x8))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple4@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (= 166 (Term_constr_id (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3)))
    :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
    :qid fresh_token_FStar.Pervasives.Native.tuple4@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple4@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9))
     (and
      (is-FStar.Pervasives.Native.Mktuple4 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple4_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple4_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple4_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple4_@3 @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple4_@_a @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple4_@_b @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple4_@_c @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple4_@_d @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple4 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple4))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,39-62,41); use=FStar.Pervasives.Native.fst(62,39-62,41)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3)
     (Tm_arrow_0c790a51c144d4dc90e225079d5b50fa @u0 @u1 @u2 @u3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3)
     (Tm_arrow_afeff7b396e043a151ef5569e10c9635 @u0 @u1 @u2 @u3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,59-62,61); use=FStar.Pervasives.Native.fst(62,59-62,61)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3)
     (Tm_arrow_add3e9307e0a7ca9c5a46437f441149c @u0 @u1 @u2 @u3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,69-62,71); use=FStar.Pervasives.Native.fst(62,69-62,71)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3)
     (Tm_arrow_f70fb05022544df97f2d8c7fe4db60a6 @u0 @u1 @u2 @u3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :pattern ((FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.1))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.2))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :pattern
      ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.3))
   ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (implies
      (and
       (HasType @x4 (Tm_type @u0))
       (HasType @x5 (Tm_type @u1))
       (HasType @x6 (Tm_type @u2))
       (HasType @x7 (Tm_type @u3)))
      (HasType
       (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
     :qid kinding_FStar.Pervasives.Native.tuple4@tok.4)))
  :named kinding_FStar.Pervasives.Native.tuple4@tok))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,39-62,41); use=FStar.Pervasives.Native.fst(62,39-62,41)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (FStar.Pervasives.Native.Mktuple4_@_1 @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple4_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple4_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (FStar.Pervasives.Native.Mktuple4_@_2 @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple4_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple4_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,59-62,61); use=FStar.Pervasives.Native.fst(62,59-62,61)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (FStar.Pervasives.Native.Mktuple4_@_3 @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple4_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple4_@_3))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,69-62,71); use=FStar.Pervasives.Native.fst(62,69-62,71)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (FStar.Pervasives.Native.Mktuple4_@_4 @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple4_@_4))
  :named proj_equation_FStar.Pervasives.Native.Mktuple4_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@0
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @u3)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_1
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_2
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x9)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_3
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x10)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_4
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x11)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_a
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_b
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_c
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Universe)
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
     (@x11 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple4_@_d
      (FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple4_@_d))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,28-62,36); use=FStar.Pervasives.Native.fst(62,28-62,36)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
      (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple4 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)
       (FStar.Pervasives.Native.tuple4 @u1 @u2 @u3 @u4 @x13 @x14 @x15 @x16)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple4))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple4))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,39-62,41); use=FStar.Pervasives.Native.fst(62,39-62,41)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(62,39-62,41); use=FStar.Pervasives.Native.fst(62,39-62,41)
    (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3) @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3) @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
    (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3) @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3) @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,59-62,61); use=FStar.Pervasives.Native.fst(62,59-62,61)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(62,59-62,61); use=FStar.Pervasives.Native.fst(62,59-62,61)
    (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3) @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3) @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___3.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,69-62,71); use=FStar.Pervasives.Native.fst(62,69-62,71)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(62,69-62,71); use=FStar.Pervasives.Native.fst(62,69-62,71)
    (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3) @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3) @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___4.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple4; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,5-62,11); use=FStar.Pervasives.Native.fst(62,5-62,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
      @x7)
     (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple4@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
       @x7))
    :pattern ((FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Pervasives.Native.tuple4@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple4@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,39-62,41); use=FStar.Pervasives.Native.fst(62,39-62,41)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
      @x4))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple4__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,49-62,51); use=FStar.Pervasives.Native.fst(62,49-62,51)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
      @x5))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple4__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,59-62,61); use=FStar.Pervasives.Native.fst(62,59-62,61)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
      @x6))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple4__item___3))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple4__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(62,69-62,71); use=FStar.Pervasives.Native.fst(62,69-62,71)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Pervasives.Native.tuple4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
      @x7))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple4__item___4))
(push) ;; push{1
; universe local constant
(declare-fun uu___44 () Universe)
; universe local constant
(declare-fun uu___45 () Universe)
; universe local constant
(declare-fun uu___46 () Universe)
; universe local constant
(declare-fun uu___47 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok @u0 @u1 @u2 @u3) @x4)
         @x5)
        @x6)
       @x7)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___1 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid @kick_partial_app_e869495c6c12bb702b931a882f0e8da0))
  :named @kick_partial_app_e869495c6c12bb702b931a882f0e8da0))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_e5bee02fd7dc1330f519ce22d1850adf))
  :named @kick_partial_app_e5bee02fd7dc1330f519ce22d1850adf))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok @u0 @u1 @u2 @u3) @x4)
         @x5)
        @x6)
       @x7)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___2 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid @kick_partial_app_4e7fd1df4f77b1174539913f3f200cd0))
  :named @kick_partial_app_4e7fd1df4f77b1174539913f3f200cd0))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_656d6dbb584e4d4ed5ced375cb02b715))
  :named @kick_partial_app_656d6dbb584e4d4ed5ced375cb02b715))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok @u0 @u1 @u2 @u3) @x4)
         @x5)
        @x6)
       @x7)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid @kick_partial_app_f37efd31b198952760470701e31b44df))
  :named @kick_partial_app_f37efd31b198952760470701e31b44df))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_2cc8f87ea262165b5a65873b4b13dba1))
  :named @kick_partial_app_2cc8f87ea262165b5a65873b4b13dba1))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok @u0 @u1 @u2 @u3) @x4)
         @x5)
        @x6)
       @x7)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple4__item___4 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
    :qid @kick_partial_app_5b988cda1fac99445219cd9057bdd0cd))
  :named @kick_partial_app_5b988cda1fac99445219cd9057bdd0cd))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_ba86f219bafa8ca635306b746daf2368))
  :named @kick_partial_app_ba86f219bafa8ca635306b746daf2368))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (d: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a)
;   (d2: Pulse.Lib.NonInformative.non_informative b)
;   (d3: Pulse.Lib.NonInformative.non_informative c)
;   (d4: Pulse.Lib.NonInformative.non_informative d).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b & c & d ==>
;     (forall (p: FStar.Ghost.erased (a & b & c & d)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple4?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple4?._2 p),
;         d3.reveal (FStar.Ghost.elift1 Mktuple4?._3 p),
;         d4.reveal (FStar.Ghost.elift1 Mktuple4?._4 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple4’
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
       (HasType @x0 (Tm_type uu___44))
       (HasType @x1 (Tm_type uu___45))
       (HasType @x2 (Tm_type uu___46))
       (HasType @x3 (Tm_type uu___47))
       (HasType @x4 (Pulse.Lib.NonInformative.non_informative uu___44 @x0))
       (HasType @x5 (Pulse.Lib.NonInformative.non_informative uu___45 @x1))
       (HasType @x6 (Pulse.Lib.NonInformative.non_informative uu___46 @x2))
       (HasType @x7 (Pulse.Lib.NonInformative.non_informative uu___47 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(54,2-57,64)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(54,2-57,64)
          (= @x8 (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)))
         ;; def=Pulse.Lib.NonInformative.fst(54,2-57,64); use=Pulse.Lib.NonInformative.fst(54,2-57,64)
         (forall ((@x9 Term))
          (! (implies
            (HasType
             @x9
             (FStar.Ghost.erased
              (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
              (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(54,21-57,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(54,21-57,62)
             (=
              (FStar.Pervasives.Native.Mktuple4
               uu___44
               uu___45
               uu___46
               uu___47
               @x0
               @x1
               @x2
               @x3
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___44)
                  @x0)
                 @x4)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
                 uu___44
                 (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Pervasives.Native.__proj__Mktuple4__item___1@tok
                      uu___44
                      uu___45
                      uu___46
                      uu___47)
                     @x0)
                    @x1)
                   @x2)
                  @x3)
                 @x9))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___45)
                  @x1)
                 @x5)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
                 uu___45
                 (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Pervasives.Native.__proj__Mktuple4__item___2@tok
                      uu___44
                      uu___45
                      uu___46
                      uu___47)
                     @x0)
                    @x1)
                   @x2)
                  @x3)
                 @x9))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___46)
                  @x2)
                 @x6)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
                 uu___46
                 (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)
                 @x2
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Pervasives.Native.__proj__Mktuple4__item___3@tok
                      uu___44
                      uu___45
                      uu___46
                      uu___47)
                     @x0)
                    @x1)
                   @x2)
                  @x3)
                 @x9))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___47)
                  @x3)
                 @x7)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
                 uu___47
                 (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Pervasives.Native.__proj__Mktuple4__item___4@tok
                      uu___44
                      uu___45
                      uu___46
                      uu___47)
                     @x0)
                    @x1)
                   @x2)
                  @x3)
                 @x9)))
              (FStar.Ghost.reveal
               (U_max (U_max (U_max uu___44 uu___47) uu___46) uu___45)
               (FStar.Pervasives.Native.tuple4 uu___44 uu___45 uu___46 uu___47 @x0 @x1 @x2 @x3)
               @x9))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple4, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@4 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_5 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_d (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple5_@_e (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___1
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok
 (Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___2
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok
 (Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___3
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok
 (Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___4
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok
 (Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___5
 (Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok
 (Universe Universe Universe Universe Universe)
 Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple5
 (Universe Universe Universe Universe Universe Term Term Term Term Term)
 Term)
; token
(declare-fun FStar.Pervasives.Native.tuple5@tok (Universe Universe Universe Universe Universe) Term)
; projectee: 'a & 'b & 'c & 'd & 'e -> 'e
(declare-fun
 Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c
 (Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e -> 'd
(declare-fun
 Tm_arrow_68dc97fecff4a0374b5437845b8e8c70
 (Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e -> 'a
(declare-fun
 Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d
 (Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e -> 'b
(declare-fun
 Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa
 (Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e -> 'c
(declare-fun
 Tm_arrow_ee6c295c804c147a17ad22e0ffb13232
 (Universe Universe Universe Universe Universe)
 Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple5 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 193)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple5
    (FStar.Pervasives.Native.Mktuple5_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_e __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_4 __@x0)
    (FStar.Pervasives.Native.Mktuple5_@_5 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple4; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_6c0f77671a5b9479548f0bbab2e5484a))
  :named @kick_partial_app_6c0f77671a5b9479548f0bbab2e5484a))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple4; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_9629d0ff84b37d344fc796cbde1a81c2))
  :named @kick_partial_app_9629d0ff84b37d344fc796cbde1a81c2))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple4; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_9db6ac150fb53cd5b8de4b381a8a57aa))
  :named @kick_partial_app_9db6ac150fb53cd5b8de4b381a8a57aa))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple4; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_aa8ca73d49a8458b9178beb75d29848d))
  :named @kick_partial_app_aa8ca73d49a8458b9178beb75d29848d))
; interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c @u1 @u2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5))
          (HasType @x11 (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11)
          @x10))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.2))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.3))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)) (HasType @x8 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.4))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.5))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c @u1 @u2 @u3 @u4 @u5)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c))
; interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68dc97fecff4a0374b5437845b8e8c70 @u1 @u2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5))
          (HasType @x11 (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11)
          @x9))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.2))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.3))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)) (HasType @x8 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.4))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.5))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68dc97fecff4a0374b5437845b8e8c70 @u1 @u2 @u3 @u4 @u5)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_68dc97fecff4a0374b5437845b8e8c70))
; interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d @u1 @u2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5))
          (HasType @x11 (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11)
          @x6))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.2))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.3))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)) (HasType @x8 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.4))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.5))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d @u1 @u2 @u3 @u4 @u5)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d))
; interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa @u1 @u2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5))
          (HasType @x11 (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11)
          @x7))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.2))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.3))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)) (HasType @x8 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.4))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.5))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa @u1 @u2 @u3 @u4 @u5)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa))
; interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6c295c804c147a17ad22e0ffb13232 @u1 @u2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5))
          (HasType @x11 (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11)
          @x8))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.2))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.3))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 (Tm_type @u1)) (HasType @x7 (Tm_type @u2)) (HasType @x8 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.4))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.5))
      ;; def=FStar.Pervasives.Native.fst(64,12-65,12); use=FStar.Pervasives.Native.fst(64,12-65,12)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type @u1))
          (HasType @x7 (Tm_type @u2))
          (HasType @x8 (Tm_type @u3))
          (HasType @x9 (Tm_type @u4))
          (HasType @x10 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6c295c804c147a17ad22e0ffb13232 @u1 @u2 @u3 @u4 @u5)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ee6c295c804c147a17ad22e0ffb13232))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     193
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)))
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple5))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple5))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     186
     (Term_constr_id (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple5))
  :named constructor_distinct_FStar.Pervasives.Native.tuple5))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (HasTypeFuel @u0 @x16 (Tm_type @u1))
      (HasTypeFuel @u0 @x17 (Tm_type @u2))
      (HasTypeFuel @u0 @x18 (Tm_type @u3))
      (HasTypeFuel @u0 @x19 (Tm_type @u4))
      (HasTypeFuel @u0 @x20 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x16)
      (HasTypeFuel @u0 @x12 @x17)
      (HasTypeFuel @u0 @x13 @x18)
      (HasTypeFuel @u0 @x14 @x19)
      (HasTypeFuel @u0 @x15 @x20)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple5))
  :named data_elim_FStar.Pervasives.Native.Mktuple5))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x8 (Tm_type @u3))
      (HasTypeFuel @u0 @x9 (Tm_type @u4))
      (HasTypeFuel @u0 @x10 (Tm_type @u5))
      (HasTypeFuel @u0 @x11 @x6)
      (HasTypeFuel @u0 @x12 @x7)
      (HasTypeFuel @u0 @x13 @x8)
      (HasTypeFuel @u0 @x14 @x9)
      (HasTypeFuel @u0 @x15 @x10))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple5@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (= 187 (Term_constr_id (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4)))
    :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
    :qid fresh_token_FStar.Pervasives.Native.tuple5@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple5@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11))
     (and
      (is-FStar.Pervasives.Native.Mktuple5 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple5_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple5_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple5_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple5_@3 @x1))
      (= @u6 (FStar.Pervasives.Native.Mktuple5_@4 @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple5_@_a @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple5_@_b @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple5_@_c @x1))
      (= @x10 (FStar.Pervasives.Native.Mktuple5_@_d @x1))
      (= @x11 (FStar.Pervasives.Native.Mktuple5_@_e @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple5 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple5))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,15-65,17); use=FStar.Pervasives.Native.fst(65,15-65,17)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4)
     (Tm_arrow_753c96f42d510a5f82c50461fa4a0d7d @u0 @u1 @u2 @u3 @u4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4)
     (Tm_arrow_db2f6d6f590a36fdda5ca161d1f5e0aa @u0 @u1 @u2 @u3 @u4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,35-65,37); use=FStar.Pervasives.Native.fst(65,35-65,37)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4)
     (Tm_arrow_ee6c295c804c147a17ad22e0ffb13232 @u0 @u1 @u2 @u3 @u4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,45-65,47); use=FStar.Pervasives.Native.fst(65,45-65,47)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4)
     (Tm_arrow_68dc97fecff4a0374b5437845b8e8c70 @u0 @u1 @u2 @u3 @u4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,55-65,57); use=FStar.Pervasives.Native.fst(65,55-65,57)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4)
     (Tm_arrow_4baae2f91055a0e62fbfe124d1babc2c @u0 @u1 @u2 @u3 @u4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :pattern ((FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@x5 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.1))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.2))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
       @x7))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.3))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.4))
   ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x5 (Tm_type @u0))
       (HasType @x6 (Tm_type @u1))
       (HasType @x7 (Tm_type @u2))
       (HasType @x8 (Tm_type @u3))
       (HasType @x9 (Tm_type @u4)))
      (HasType
       (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max (U_max (U_max (U_max @u0 @u4) @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     :qid kinding_FStar.Pervasives.Native.tuple5@tok.5)))
  :named kinding_FStar.Pervasives.Native.tuple5@tok))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,15-65,17); use=FStar.Pervasives.Native.fst(65,15-65,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_1 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_2 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,35-65,37); use=FStar.Pervasives.Native.fst(65,35-65,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_3 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_3))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,45-65,47); use=FStar.Pervasives.Native.fst(65,45-65,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_4 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_4))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_4))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,55-65,57); use=FStar.Pervasives.Native.fst(65,55-65,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (FStar.Pervasives.Native.Mktuple5_@_5 @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple5_@_5))
  :named proj_equation_FStar.Pervasives.Native.Mktuple5_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@0
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u0)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u1)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u2)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u3)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @u4)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_1
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x10)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_2
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x11)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_3
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x12)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_4
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x13)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_5
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x14)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_a
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x5)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_b
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x6)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_c
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x7)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_d
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x8)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple5_@_e
      (FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
     @x9)
    :pattern
     ((FStar.Pervasives.Native.Mktuple5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple5_@_e))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,4-65,12); use=FStar.Pervasives.Native.fst(65,4-65,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple5
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15)
      (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x14
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.Pervasives.Native.Mktuple5
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple5
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15)
       (FStar.Pervasives.Native.tuple5 @u1 @u2 @u3 @u4 @u5 @x16 @x17 @x18 @x19 @x20)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple5))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple5))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,15-65,17); use=FStar.Pervasives.Native.fst(65,15-65,17)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(65,15-65,17); use=FStar.Pervasives.Native.fst(65,15-65,17)
    (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       (FStar.Pervasives.Native.__proj__Mktuple5__item___1
        @u0
        @u1
        @u2
        @u3
        @u4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9)
         @x10))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple5__item___1
         @u0
         @u1
         @u2
         @u3
         @u4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
    (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       (FStar.Pervasives.Native.__proj__Mktuple5__item___2
        @u0
        @u1
        @u2
        @u3
        @u4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9)
         @x10))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
         @u0
         @u1
         @u2
         @u3
         @u4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,35-65,37); use=FStar.Pervasives.Native.fst(65,35-65,37)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(65,35-65,37); use=FStar.Pervasives.Native.fst(65,35-65,37)
    (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       (FStar.Pervasives.Native.__proj__Mktuple5__item___3
        @u0
        @u1
        @u2
        @u3
        @u4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9)
         @x10))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple5__item___3
         @u0
         @u1
         @u2
         @u3
         @u4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___3.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,45-65,47); use=FStar.Pervasives.Native.fst(65,45-65,47)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(65,45-65,47); use=FStar.Pervasives.Native.fst(65,45-65,47)
    (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       (FStar.Pervasives.Native.__proj__Mktuple5__item___4
        @u0
        @u1
        @u2
        @u3
        @u4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9)
         @x10))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple5__item___4
         @u0
         @u1
         @u2
         @u3
         @u4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___4.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,55-65,57); use=FStar.Pervasives.Native.fst(65,55-65,57)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(65,55-65,57); use=FStar.Pervasives.Native.fst(65,55-65,57)
    (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       (FStar.Pervasives.Native.__proj__Mktuple5__item___5
        @u0
        @u1
        @u2
        @u3
        @u4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9)
         @x10))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple5__item___5
         @u0
         @u1
         @u2
         @u3
         @u4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___5.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple5; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(64,5-64,11); use=FStar.Pervasives.Native.fst(64,5-64,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
        @x7)
       @x8)
      @x9)
     (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple5@tok @u0 @u1 @u2 @u3 @u4) @x5) @x6)
         @x7)
        @x8)
       @x9))
    :pattern ((FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_FStar.Pervasives.Native.tuple5@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple5@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,15-65,17); use=FStar.Pervasives.Native.fst(65,15-65,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x5))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,25-65,27); use=FStar.Pervasives.Native.fst(65,25-65,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x6))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,35-65,37); use=FStar.Pervasives.Native.fst(65,35-65,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x7))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___3))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,45-65,47); use=FStar.Pervasives.Native.fst(65,45-65,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___4))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple5__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(65,55-65,57); use=FStar.Pervasives.Native.fst(65,55-65,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (implies
     (and
      (HasType @x5 (Tm_type @u0))
      (HasType @x6 (Tm_type @u1))
      (HasType @x7 (Tm_type @u2))
      (HasType @x8 (Tm_type @u3))
      (HasType @x9 (Tm_type @u4))
      (HasType @x10 (FStar.Pervasives.Native.tuple5 @u0 @u1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple5__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10)
      @x9))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple5__item___5))
(push) ;; push{1
; universe local constant
(declare-fun uu___54 () Universe)
; universe local constant
(declare-fun uu___55 () Universe)
; universe local constant
(declare-fun uu___56 () Universe)
; universe local constant
(declare-fun uu___57 () Universe)
; universe local constant
(declare-fun uu___58 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok @u0 @u1 @u2 @u3 @u4) @x5)
          @x6)
         @x7)
        @x8)
       @x9)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid @kick_partial_app_d8317e6cad1ab85efc99a66bf79ed562))
  :named @kick_partial_app_d8317e6cad1ab85efc99a66bf79ed562))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_c48babc2bd09c1cf68426e0f55d9c56b))
  :named @kick_partial_app_c48babc2bd09c1cf68426e0f55d9c56b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok @u0 @u1 @u2 @u3 @u4) @x5)
          @x6)
         @x7)
        @x8)
       @x9)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid @kick_partial_app_56e2c1ce428ba54d27913a7aba4a57fd))
  :named @kick_partial_app_56e2c1ce428ba54d27913a7aba4a57fd))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_ebb6d4c4e9df3c9adda022fb74ef0f35))
  :named @kick_partial_app_ebb6d4c4e9df3c9adda022fb74ef0f35))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok @u0 @u1 @u2 @u3 @u4) @x5)
          @x6)
         @x7)
        @x8)
       @x9)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid @kick_partial_app_3d4264d9db1a8673875d1fde8d51106b))
  :named @kick_partial_app_3d4264d9db1a8673875d1fde8d51106b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_88bab91bc6ee9194013333ef0a71e1c5))
  :named @kick_partial_app_88bab91bc6ee9194013333ef0a71e1c5))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok @u0 @u1 @u2 @u3 @u4) @x5)
          @x6)
         @x7)
        @x8)
       @x9)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid @kick_partial_app_3de6b528d70792b7be584c9da0f830fa))
  :named @kick_partial_app_3de6b528d70792b7be584c9da0f830fa))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_2cbc0a6f9e44d8f392b8e36f061c3e1a))
  :named @kick_partial_app_2cbc0a6f9e44d8f392b8e36f061c3e1a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple5__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok @u0 @u1 @u2 @u3 @u4) @x5)
          @x6)
         @x7)
        @x8)
       @x9)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple5__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10))
    :qid @kick_partial_app_6ea1afd6d949bc7d337977746738ae61))
  :named @kick_partial_app_6ea1afd6d949bc7d337977746738ae61))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_3c1b406498345c246fd4a8e4ba9d70d6))
  :named @kick_partial_app_3c1b406498345c246fd4a8e4ba9d70d6))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (e: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a) (d2: Pulse.Lib.NonInformative.non_informative b)
;   (d3: Pulse.Lib.NonInformative.non_informative c) (d4: Pulse.Lib.NonInformative.non_informative d)
;   (d5: Pulse.Lib.NonInformative.non_informative e).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b & c & d & e ==>
;     (forall (p: FStar.Ghost.erased (a & b & c & d & e)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple5?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple5?._2 p),
;         d3.reveal (FStar.Ghost.elift1 Mktuple5?._3 p),
;         d4.reveal (FStar.Ghost.elift1 Mktuple5?._4 p),
;         d5.reveal (FStar.Ghost.elift1 Mktuple5?._5 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple5’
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
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___54))
       (HasType @x1 (Tm_type uu___55))
       (HasType @x2 (Tm_type uu___56))
       (HasType @x3 (Tm_type uu___57))
       (HasType @x4 (Tm_type uu___58))
       (HasType @x5 (Pulse.Lib.NonInformative.non_informative uu___54 @x0))
       (HasType @x6 (Pulse.Lib.NonInformative.non_informative uu___55 @x1))
       (HasType @x7 (Pulse.Lib.NonInformative.non_informative uu___56 @x2))
       (HasType @x8 (Pulse.Lib.NonInformative.non_informative uu___57 @x3))
       (HasType @x9 (Pulse.Lib.NonInformative.non_informative uu___58 @x4)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(68,2-72,64)
      (forall ((@x10 Term))
       (! (implies
         (and
          (HasType
           @x10
           (Tm_type (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(68,2-72,64)
          (=
           @x10
           (FStar.Pervasives.Native.tuple5
            uu___54
            uu___55
            uu___56
            uu___57
            uu___58
            @x0
            @x1
            @x2
            @x3
            @x4)))
         ;; def=Pulse.Lib.NonInformative.fst(68,2-72,64); use=Pulse.Lib.NonInformative.fst(68,2-72,64)
         (forall ((@x11 Term))
          (! (implies
            (HasType
             @x11
             (FStar.Ghost.erased
              (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
              (FStar.Pervasives.Native.tuple5
               uu___54
               uu___55
               uu___56
               uu___57
               uu___58
               @x0
               @x1
               @x2
               @x3
               @x4)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(68,21-72,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(68,21-72,62)
             (=
              (FStar.Pervasives.Native.Mktuple5
               uu___54
               uu___55
               uu___56
               uu___57
               uu___58
               @x0
               @x1
               @x2
               @x3
               @x4
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___54)
                  @x0)
                 @x5)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
                 uu___54
                 (FStar.Pervasives.Native.tuple5
                  uu___54
                  uu___55
                  uu___56
                  uu___57
                  uu___58
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Pervasives.Native.__proj__Mktuple5__item___1@tok
                       uu___54
                       uu___55
                       uu___56
                       uu___57
                       uu___58)
                      @x0)
                     @x1)
                    @x2)
                   @x3)
                  @x4)
                 @x11))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___55)
                  @x1)
                 @x6)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
                 uu___55
                 (FStar.Pervasives.Native.tuple5
                  uu___54
                  uu___55
                  uu___56
                  uu___57
                  uu___58
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Pervasives.Native.__proj__Mktuple5__item___2@tok
                       uu___54
                       uu___55
                       uu___56
                       uu___57
                       uu___58)
                      @x0)
                     @x1)
                    @x2)
                   @x3)
                  @x4)
                 @x11))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___56)
                  @x2)
                 @x7)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
                 uu___56
                 (FStar.Pervasives.Native.tuple5
                  uu___54
                  uu___55
                  uu___56
                  uu___57
                  uu___58
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4)
                 @x2
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Pervasives.Native.__proj__Mktuple5__item___3@tok
                       uu___54
                       uu___55
                       uu___56
                       uu___57
                       uu___58)
                      @x0)
                     @x1)
                    @x2)
                   @x3)
                  @x4)
                 @x11))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___57)
                  @x3)
                 @x8)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
                 uu___57
                 (FStar.Pervasives.Native.tuple5
                  uu___54
                  uu___55
                  uu___56
                  uu___57
                  uu___58
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4)
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Pervasives.Native.__proj__Mktuple5__item___4@tok
                       uu___54
                       uu___55
                       uu___56
                       uu___57
                       uu___58)
                      @x0)
                     @x1)
                    @x2)
                   @x3)
                  @x4)
                 @x11))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___58)
                  @x4)
                 @x9)
                (FStar.Ghost.elift1
                 (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
                 uu___58
                 (FStar.Pervasives.Native.tuple5
                  uu___54
                  uu___55
                  uu___56
                  uu___57
                  uu___58
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4)
                 @x4
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Pervasives.Native.__proj__Mktuple5__item___5@tok
                       uu___54
                       uu___55
                       uu___56
                       uu___57
                       uu___58)
                      @x0)
                     @x1)
                    @x2)
                   @x3)
                  @x4)
                 @x11)))
              (FStar.Ghost.reveal
               (U_max (U_max (U_max (U_max uu___54 uu___58) uu___57) uu___56) uu___55)
               (FStar.Pervasives.Native.tuple5
                uu___54
                uu___55
                uu___56
                uu___57
                uu___58
                @x0
                @x1
                @x2
                @x3
                @x4)
               @x11))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple5, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple6
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@4 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@5 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_5 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_6 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_d (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_e (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple6_@_f (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___1
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___2
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___3
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___4
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___5
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___6
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple6
 (Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
; token
(declare-fun
 FStar.Pervasives.Native.tuple6@tok
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'a
(declare-fun
 Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'b
(declare-fun
 Tm_arrow_1121e31592e11fe0df72d306c86f0da2
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'f
(declare-fun
 Tm_arrow_742345850fd85f5d927de76be9860566
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'c
(declare-fun
 Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'd
(declare-fun
 Tm_arrow_bda6482eda125a09266ee5824032c4da
 (Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f -> 'e
(declare-fun
 Tm_arrow_ebb408f16d2d76790280ae8fce810fb7
 (Universe Universe Universe Universe Universe Universe)
 Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple6 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 216)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple6
    (FStar.Pervasives.Native.Mktuple6_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@4 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@5 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_e __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_f __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_4 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_5 __@x0)
    (FStar.Pervasives.Native.Mktuple6_@_6 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple5; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_025965046ffa7816b8b3bc299605b635))
  :named @kick_partial_app_025965046ffa7816b8b3bc299605b635))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple5; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_5e2078c984950149d7c168873c7ebfd4))
  :named @kick_partial_app_5e2078c984950149d7c168873c7ebfd4))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple5; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_71a25f62fef3d9f2ade5cd884ed2cc69))
  :named @kick_partial_app_71a25f62fef3d9f2ade5cd884ed2cc69))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple5; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_7c4b780d563e5970ba65c1a527f4d849))
  :named @kick_partial_app_7c4b780d563e5970ba65c1a527f4d849))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple5; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_9a6d96c65827a6710f7f30472e1065f7))
  :named @kick_partial_app_9a6d96c65827a6710f7f30472e1065f7))
; interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x7))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb))
; interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1121e31592e11fe0df72d306c86f0da2 @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x8))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1121e31592e11fe0df72d306c86f0da2 @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_1121e31592e11fe0df72d306c86f0da2))
; interpretation_Tm_arrow_742345850fd85f5d927de76be9860566
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_742345850fd85f5d927de76be9860566 @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x12))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_742345850fd85f5d927de76be9860566 @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_742345850fd85f5d927de76be9860566))
; interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383 @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x9))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383 @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383))
; interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bda6482eda125a09266ee5824032c4da @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x10))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bda6482eda125a09266ee5824032c4da @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_bda6482eda125a09266ee5824032c4da))
; interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ebb408f16d2d76790280ae8fce810fb7 @u1 @u2 @u3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6))
          (HasType
           @x13
           (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13)
          @x11))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)
           @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.2))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.3))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 (Tm_type @u1)) (HasType @x8 (Tm_type @u2)) (HasType @x9 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.4))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.5))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.6))
      ;; def=FStar.Pervasives.Native.fst(67,12-68,12); use=FStar.Pervasives.Native.fst(67,12-68,12)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x7 (Tm_type @u1))
          (HasType @x8 (Tm_type @u2))
          (HasType @x9 (Tm_type @u3))
          (HasType @x10 (Tm_type @u4))
          (HasType @x11 (Tm_type @u5))
          (HasType @x12 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ebb408f16d2d76790280ae8fce810fb7 @u1 @u2 @u3 @u4 @u5 @u6)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ebb408f16d2d76790280ae8fce810fb7))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     216
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17)))
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple6))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple6))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     209
     (Term_constr_id
      (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :pattern ((FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple6))
  :named constructor_distinct_FStar.Pervasives.Native.tuple6))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple6
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18)
      (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x19 @x20 @x21 @x22 @x23 @x24))
     (and
      (HasTypeFuel @u0 @x19 (Tm_type @u1))
      (HasTypeFuel @u0 @x20 (Tm_type @u2))
      (HasTypeFuel @u0 @x21 (Tm_type @u3))
      (HasTypeFuel @u0 @x22 (Tm_type @u4))
      (HasTypeFuel @u0 @x23 (Tm_type @u5))
      (HasTypeFuel @u0 @x24 (Tm_type @u6))
      (HasTypeFuel @u0 @x13 @x19)
      (HasTypeFuel @u0 @x14 @x20)
      (HasTypeFuel @u0 @x15 @x21)
      (HasTypeFuel @u0 @x16 @x22)
      (HasTypeFuel @u0 @x17 @x23)
      (HasTypeFuel @u0 @x18 @x24)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple6
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18)
       (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x19 @x20 @x21 @x22 @x23 @x24)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple6))
  :named data_elim_FStar.Pervasives.Native.Mktuple6))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x9 (Tm_type @u3))
      (HasTypeFuel @u0 @x10 (Tm_type @u4))
      (HasTypeFuel @u0 @x11 (Tm_type @u5))
      (HasTypeFuel @u0 @x12 (Tm_type @u6))
      (HasTypeFuel @u0 @x13 @x7)
      (HasTypeFuel @u0 @x14 @x8)
      (HasTypeFuel @u0 @x15 @x9)
      (HasTypeFuel @u0 @x16 @x10)
      (HasTypeFuel @u0 @x17 @x11)
      (HasTypeFuel @u0 @x18 @x12))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple6
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18)
      (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple6
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18)
       (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple6@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple6@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (= 210 (Term_constr_id (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5)))
    :pattern ((FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid fresh_token_FStar.Pervasives.Native.tuple6@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple6@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple6 @u2 @u3 @u4 @u5 @u6 @u7 @x8 @x9 @x10 @x11 @x12 @x13))
     (and
      (is-FStar.Pervasives.Native.Mktuple6 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple6_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple6_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple6_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple6_@3 @x1))
      (= @u6 (FStar.Pervasives.Native.Mktuple6_@4 @x1))
      (= @u7 (FStar.Pervasives.Native.Mktuple6_@5 @x1))
      (= @x8 (FStar.Pervasives.Native.Mktuple6_@_a @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple6_@_b @x1))
      (= @x10 (FStar.Pervasives.Native.Mktuple6_@_c @x1))
      (= @x11 (FStar.Pervasives.Native.Mktuple6_@_d @x1))
      (= @x12 (FStar.Pervasives.Native.Mktuple6_@_e @x1))
      (= @x13 (FStar.Pervasives.Native.Mktuple6_@_f @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple6 @u2 @u3 @u4 @u5 @u6 @u7 @x8 @x9 @x10 @x11 @x12 @x13)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple6))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple6))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,15-68,17); use=FStar.Pervasives.Native.fst(68,15-68,17)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_024874d15b833686d1b83cc3ae4bd1bb @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,25-68,27); use=FStar.Pervasives.Native.fst(68,25-68,27)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_1121e31592e11fe0df72d306c86f0da2 @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,35-68,37); use=FStar.Pervasives.Native.fst(68,35-68,37)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_a0b023b892262dbdfcc1c8a4cb4f3383 @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,45-68,47); use=FStar.Pervasives.Native.fst(68,45-68,47)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_bda6482eda125a09266ee5824032c4da @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,55-68,57); use=FStar.Pervasives.Native.fst(68,55-68,57)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_ebb408f16d2d76790280ae8fce810fb7 @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,65-68,67); use=FStar.Pervasives.Native.fst(68,65-68,67)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5)
     (Tm_arrow_742345850fd85f5d927de76be9860566 @u0 @u1 @u2 @u3 @u4 @u5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5))
     :pattern ((FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.1))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term)
      (@x7 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7))
     :pattern
      ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.2))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
       @x8))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
        @x8))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.3))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
        @x8)
       @x9))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
         @x8)
        @x9))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.4))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
         @x8)
        @x9)
       @x10))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
          @x8)
         @x9)
        @x10))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.5))
   ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x6 (Tm_type @u0))
       (HasType @x7 (Tm_type @u1))
       (HasType @x8 (Tm_type @u2))
       (HasType @x9 (Tm_type @u3))
       (HasType @x10 (Tm_type @u4))
       (HasType @x11 (Tm_type @u5)))
      (HasType
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)
       (Tm_type (U_max (U_max (U_max (U_max (U_max @u0 @u5) @u4) @u3) @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11))
     :qid kinding_FStar.Pervasives.Native.tuple6@tok.6)))
  :named kinding_FStar.Pervasives.Native.tuple6@tok))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,15-68,17); use=FStar.Pervasives.Native.fst(68,15-68,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_1 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,25-68,27); use=FStar.Pervasives.Native.fst(68,25-68,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_2 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,35-68,37); use=FStar.Pervasives.Native.fst(68,35-68,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_3 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_3))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,45-68,47); use=FStar.Pervasives.Native.fst(68,45-68,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_4 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_4))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_4))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,55-68,57); use=FStar.Pervasives.Native.fst(68,55-68,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_5 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_5))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_5))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,65-68,67); use=FStar.Pervasives.Native.fst(68,65-68,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___6
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.Pervasives.Native.Mktuple6_@_6 @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple6_@_6))
  :named proj_equation_FStar.Pervasives.Native.Mktuple6_@_6))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@0
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u0)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@1
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u1)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@2
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u2)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@3
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u3)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@4
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u4)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@5
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @u5)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_1
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x12)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_2
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x13)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_3
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x14)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_4
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x15)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_5
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x16)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_6
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x17)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_6))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_6))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_a
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x6)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_b
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x7)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_c
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x8)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_d
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x9)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_e
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x10)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_e))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_e))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple6_@_f
      (FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
     @x11)
    :pattern
     ((FStar.Pervasives.Native.Mktuple6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple6_@_f))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple6_@_f))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,4-68,12); use=FStar.Pervasives.Native.fst(68,4-68,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple6
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18)
      (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x19 @x20 @x21 @x22 @x23 @x24))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x14
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x16
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x17
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x18
        (FStar.Pervasives.Native.Mktuple6
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple6
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18)
       (FStar.Pervasives.Native.tuple6 @u1 @u2 @u3 @u4 @u5 @u6 @x19 @x20 @x21 @x22 @x23 @x24)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple6))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple6))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,15-68,17); use=FStar.Pervasives.Native.fst(68,15-68,17)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,15-68,17); use=FStar.Pervasives.Native.fst(68,15-68,17)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___1
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___1
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,25-68,27); use=FStar.Pervasives.Native.fst(68,25-68,27)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,25-68,27); use=FStar.Pervasives.Native.fst(68,25-68,27)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___2
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___2
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,35-68,37); use=FStar.Pervasives.Native.fst(68,35-68,37)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,35-68,37); use=FStar.Pervasives.Native.fst(68,35-68,37)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___3
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___3
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___3.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,45-68,47); use=FStar.Pervasives.Native.fst(68,45-68,47)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,45-68,47); use=FStar.Pervasives.Native.fst(68,45-68,47)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___4
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___4
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___4.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,55-68,57); use=FStar.Pervasives.Native.fst(68,55-68,57)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,55-68,57); use=FStar.Pervasives.Native.fst(68,55-68,57)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___5
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___5
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___5.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,65-68,67); use=FStar.Pervasives.Native.fst(68,65-68,67)
  (forall
    ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(68,65-68,67); use=FStar.Pervasives.Native.fst(68,65-68,67)
    (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.Pervasives.Native.__proj__Mktuple6__item___6
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple6__item___6
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___6.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple6; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(67,5-67,11); use=FStar.Pervasives.Native.fst(67,5-67,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
         @x8)
        @x9)
       @x10)
      @x11)
     (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple6@tok @u0 @u1 @u2 @u3 @u4 @u5) @x6) @x7)
          @x8)
         @x9)
        @x10)
       @x11))
    :pattern ((FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid token_correspondence_FStar.Pervasives.Native.tuple6@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple6@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,15-68,17); use=FStar.Pervasives.Native.fst(68,15-68,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x6))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,25-68,27); use=FStar.Pervasives.Native.fst(68,25-68,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x7))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,35-68,37); use=FStar.Pervasives.Native.fst(68,35-68,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___3))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,45-68,47); use=FStar.Pervasives.Native.fst(68,45-68,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x9))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___4))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,55-68,57); use=FStar.Pervasives.Native.fst(68,55-68,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___5))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple6__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(68,65-68,67); use=FStar.Pervasives.Native.fst(68,65-68,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x6 (Tm_type @u0))
      (HasType @x7 (Tm_type @u1))
      (HasType @x8 (Tm_type @u2))
      (HasType @x9 (Tm_type @u3))
      (HasType @x10 (Tm_type @u4))
      (HasType @x11 (Tm_type @u5))
      (HasType
       @x12
       (FStar.Pervasives.Native.tuple6 @u0 @u1 @u2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple6__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      @x11))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple6__item___6))
(push) ;; push{1
; universe local constant
(declare-fun uu___64 () Universe)
; universe local constant
(declare-fun uu___65 () Universe)
; universe local constant
(declare-fun uu___66 () Universe)
; universe local constant
(declare-fun uu___67 () Universe)
; universe local constant
(declare-fun uu___68 () Universe)
; universe local constant
(declare-fun uu___69 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_215431b49d2d1c305096ee326afc9b97))
  :named @kick_partial_app_215431b49d2d1c305096ee326afc9b97))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_ebb551ef08d30db5c761b24baef0a36f))
  :named @kick_partial_app_ebb551ef08d30db5c761b24baef0a36f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_95524f6fc48255cfb6ef16a1bda3ea6b))
  :named @kick_partial_app_95524f6fc48255cfb6ef16a1bda3ea6b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_7bbd11bace8f7756152c0417eef8e824))
  :named @kick_partial_app_7bbd11bace8f7756152c0417eef8e824))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_564d9eb0043a43d082d582cb66e1f195))
  :named @kick_partial_app_564d9eb0043a43d082d582cb66e1f195))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_c3504316da2bc310f6263f7ebf89096a))
  :named @kick_partial_app_c3504316da2bc310f6263f7ebf89096a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_9eb63cc81adfdb914d1a795f920e87c4))
  :named @kick_partial_app_9eb63cc81adfdb914d1a795f920e87c4))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_3dd12b086253ea1f59ca9c2d9477ab06))
  :named @kick_partial_app_3dd12b086253ea1f59ca9c2d9477ab06))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_6126b6a631838fcbb99f3fffae2dfc3d))
  :named @kick_partial_app_6126b6a631838fcbb99f3fffae2dfc3d))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_2dc63e2eb6a6dc448c1517b26fd82e97))
  :named @kick_partial_app_2dc63e2eb6a6dc448c1517b26fd82e97))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple6__item___6
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple6__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_d569a642067aceecd7c55c9554d3a97a))
  :named @kick_partial_app_d569a642067aceecd7c55c9554d3a97a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_d1a44c4295ca5fdc45bf10b814c3302c))
  :named @kick_partial_app_d1a44c4295ca5fdc45bf10b814c3302c))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (e: Type) (f: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a) (d2: Pulse.Lib.NonInformative.non_informative b)
;   (d3: Pulse.Lib.NonInformative.non_informative c) (d4: Pulse.Lib.NonInformative.non_informative d)
;   (d5: Pulse.Lib.NonInformative.non_informative e) (d6: Pulse.Lib.NonInformative.non_informative f).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b & c & d & e & f ==>
;     (forall (p: FStar.Ghost.erased (a & b & c & d & e & f)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple6?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple6?._2 p),
;         d3.reveal (FStar.Ghost.elift1 Mktuple6?._3 p),
;         d4.reveal (FStar.Ghost.elift1 Mktuple6?._4 p),
;         d5.reveal (FStar.Ghost.elift1 Mktuple6?._5 p),
;         d6.reveal (FStar.Ghost.elift1 Mktuple6?._6 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple6’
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
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___64))
       (HasType @x1 (Tm_type uu___65))
       (HasType @x2 (Tm_type uu___66))
       (HasType @x3 (Tm_type uu___67))
       (HasType @x4 (Tm_type uu___68))
       (HasType @x5 (Tm_type uu___69))
       (HasType @x6 (Pulse.Lib.NonInformative.non_informative uu___64 @x0))
       (HasType @x7 (Pulse.Lib.NonInformative.non_informative uu___65 @x1))
       (HasType @x8 (Pulse.Lib.NonInformative.non_informative uu___66 @x2))
       (HasType @x9 (Pulse.Lib.NonInformative.non_informative uu___67 @x3))
       (HasType @x10 (Pulse.Lib.NonInformative.non_informative uu___68 @x4))
       (HasType @x11 (Pulse.Lib.NonInformative.non_informative uu___69 @x5)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(84,2-89,64)
      (forall ((@x12 Term))
       (! (implies
         (and
          (HasType
           @x12
           (Tm_type
            (U_max (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66) uu___65)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(84,2-89,64)
          (=
           @x12
           (FStar.Pervasives.Native.tuple6
            uu___64
            uu___65
            uu___66
            uu___67
            uu___68
            uu___69
            @x0
            @x1
            @x2
            @x3
            @x4
            @x5)))
         ;; def=Pulse.Lib.NonInformative.fst(84,2-89,64); use=Pulse.Lib.NonInformative.fst(84,2-89,64)
         (forall ((@x13 Term))
          (! (implies
            (HasType
             @x13
             (FStar.Ghost.erased
              (U_max (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66) uu___65)
              (FStar.Pervasives.Native.tuple6
               uu___64
               uu___65
               uu___66
               uu___67
               uu___68
               uu___69
               @x0
               @x1
               @x2
               @x3
               @x4
               @x5)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(84,21-89,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(84,21-89,62)
             (=
              (FStar.Pervasives.Native.Mktuple6
               uu___64
               uu___65
               uu___66
               uu___67
               uu___68
               uu___69
               @x0
               @x1
               @x2
               @x3
               @x4
               @x5
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___64)
                  @x0)
                 @x6)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___64
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___1@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___65)
                  @x1)
                 @x7)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___65
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___2@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___66)
                  @x2)
                 @x8)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___66
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x2
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___3@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___67)
                  @x3)
                 @x9)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___67
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___4@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___68)
                  @x4)
                 @x10)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___68
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x4
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___5@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___69)
                  @x5)
                 @x11)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                  uu___65)
                 uu___69
                 (FStar.Pervasives.Native.tuple6
                  uu___64
                  uu___65
                  uu___66
                  uu___67
                  uu___68
                  uu___69
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x5
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Pervasives.Native.__proj__Mktuple6__item___6@tok
                        uu___64
                        uu___65
                        uu___66
                        uu___67
                        uu___68
                        uu___69)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x4)
                  @x5)
                 @x13)))
              (FStar.Ghost.reveal
               (U_max
                (U_max (U_max (U_max (U_max uu___64 uu___69) uu___68) uu___67) uu___66)
                uu___65)
               (FStar.Pervasives.Native.tuple6
                uu___64
                uu___65
                uu___66
                uu___67
                uu___68
                uu___69
                @x0
                @x1
                @x2
                @x3
                @x4
                @x5)
               @x13))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple6, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple7
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@3 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@4 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@5 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@6 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_4 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_5 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_6 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_7 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_c (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_d (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_e (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_f (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple7_@_g (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___1
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___2
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___3
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___4
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___5
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___6
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___7
 (Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Universe
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.tuple7
 (Universe Universe Universe Universe Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; token
(declare-fun
 FStar.Pervasives.Native.tuple7@tok
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'c
(declare-fun
 Tm_arrow_0bc39441e026d37af6f6f0689d1da667
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'd
(declare-fun
 Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'a
(declare-fun
 Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'b
(declare-fun
 Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'e
(declare-fun
 Tm_arrow_887385eb68eda5f64082ac0c24a0b62e
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'f
(declare-fun
 Tm_arrow_e0c03268b7b65792d9d344e9d70e744a
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; projectee: 'a & 'b & 'c & 'd & 'e & 'f & 'g -> 'g
(declare-fun
 Tm_arrow_f6a789b727f4805f88edb718c497c0bc
 (Universe Universe Universe Universe Universe Universe Universe)
 Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple7 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 241)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple7
    (FStar.Pervasives.Native.Mktuple7_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@3 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@4 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@5 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@6 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_d __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_e __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_f __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_g __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_3 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_4 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_5 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_6 __@x0)
    (FStar.Pervasives.Native.Mktuple7_@_7 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_29819c8164ca528c245d933d5768b25d))
  :named @kick_partial_app_29819c8164ca528c245d933d5768b25d))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_2e167287e6f6f061a796e8cf5873d31a))
  :named @kick_partial_app_2e167287e6f6f061a796e8cf5873d31a))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_9002e05849b48497a4221d637bc65b82))
  :named @kick_partial_app_9002e05849b48497a4221d637bc65b82))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_ae7f0daf491e9590499840d686a68965))
  :named @kick_partial_app_ae7f0daf491e9590499840d686a68965))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_d2053ca4c49454993cf97e3f4a9e7310))
  :named @kick_partial_app_d2053ca4c49454993cf97e3f4a9e7310))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.NonInformative.non_informative_tuple6; Namespace Pulse.Lib.NonInformative
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_e5c0766f7aa58254b4d40e991adbe41a))
  :named @kick_partial_app_e5c0766f7aa58254b4d40e991adbe41a))
; interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0bc39441e026d37af6f6f0689d1da667 @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x10))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_0bc39441e026d37af6f6f0689d1da667 @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_0bc39441e026d37af6f6f0689d1da667))
; interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x11))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c))
; interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x8))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a))
; interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2 @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x9))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2 @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2))
; interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_887385eb68eda5f64082ac0c24a0b62e @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x12))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_887385eb68eda5f64082ac0c24a0b62e @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_887385eb68eda5f64082ac0c24a0b62e))
; interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e0c03268b7b65792d9d344e9d70e744a @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x13))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e0c03268b7b65792d9d344e9d70e744a @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_e0c03268b7b65792d9d344e9d70e744a))
; interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f6a789b727f4805f88edb718c497c0bc @u1 @u2 @u3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall
        ((@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term)
         (@x14 Term)
         (@x15 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7))
          (HasType
           @x15
           (FStar.Pervasives.Native.tuple7
            @u1
            @u2
            @u3
            @u4
            @u5
            @u6
            @u7
            @x8
            @x9
            @x10
            @x11
            @x12
            @x13
            @x14)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15)
          @x14))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
             @x13)
            @x14)
           @x15))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.2))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.3))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x8 (Tm_type @u1)) (HasType @x9 (Tm_type @u2)) (HasType @x10 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.4))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.5))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.6))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12) @x13))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.7))
      ;; def=FStar.Pervasives.Native.fst(70,12-71,12); use=FStar.Pervasives.Native.fst(70,12-71,12)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
       (! (implies
         (and
          (HasType @x8 (Tm_type @u1))
          (HasType @x9 (Tm_type @u2))
          (HasType @x10 (Tm_type @u3))
          (HasType @x11 (Tm_type @u4))
          (HasType @x12 (Tm_type @u5))
          (HasType @x13 (Tm_type @u6))
          (HasType @x14 (Tm_type @u7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) @x11) @x12)
            @x13)
           @x14))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc.8))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f6a789b727f4805f88edb718c497c0bc @u1 @u2 @u3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_f6a789b727f4805f88edb718c497c0bc))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     241
     (Term_constr_id
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20)))
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple7))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple7))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (=
     234
     (Term_constr_id
      (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
    :pattern
     ((FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple7))
  :named constructor_distinct_FStar.Pervasives.Native.tuple7))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term)
     (@x26 Term)
     (@x27 Term)
     (@x28 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple7
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @u7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21)
      (FStar.Pervasives.Native.tuple7 @u1 @u2 @u3 @u4 @u5 @u6 @u7 @x22 @x23 @x24 @x25 @x26 @x27 @x28))
     (and
      (HasTypeFuel @u0 @x22 (Tm_type @u1))
      (HasTypeFuel @u0 @x23 (Tm_type @u2))
      (HasTypeFuel @u0 @x24 (Tm_type @u3))
      (HasTypeFuel @u0 @x25 (Tm_type @u4))
      (HasTypeFuel @u0 @x26 (Tm_type @u5))
      (HasTypeFuel @u0 @x27 (Tm_type @u6))
      (HasTypeFuel @u0 @x28 (Tm_type @u7))
      (HasTypeFuel @u0 @x15 @x22)
      (HasTypeFuel @u0 @x16 @x23)
      (HasTypeFuel @u0 @x17 @x24)
      (HasTypeFuel @u0 @x18 @x25)
      (HasTypeFuel @u0 @x19 @x26)
      (HasTypeFuel @u0 @x20 @x27)
      (HasTypeFuel @u0 @x21 @x28)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple7
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @u7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21)
       (FStar.Pervasives.Native.tuple7
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @u7
        @x22
        @x23
        @x24
        @x25
        @x26
        @x27
        @x28)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple7))
  :named data_elim_FStar.Pervasives.Native.Mktuple7))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x9 (Tm_type @u2))
      (HasTypeFuel @u0 @x10 (Tm_type @u3))
      (HasTypeFuel @u0 @x11 (Tm_type @u4))
      (HasTypeFuel @u0 @x12 (Tm_type @u5))
      (HasTypeFuel @u0 @x13 (Tm_type @u6))
      (HasTypeFuel @u0 @x14 (Tm_type @u7))
      (HasTypeFuel @u0 @x15 @x8)
      (HasTypeFuel @u0 @x16 @x9)
      (HasTypeFuel @u0 @x17 @x10)
      (HasTypeFuel @u0 @x18 @x11)
      (HasTypeFuel @u0 @x19 @x12)
      (HasTypeFuel @u0 @x20 @x13)
      (HasTypeFuel @u0 @x21 @x14))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple7
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @u7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21)
      (FStar.Pervasives.Native.tuple7 @u1 @u2 @u3 @u4 @u5 @u6 @u7 @x8 @x9 @x10 @x11 @x12 @x13 @x14)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple7
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @u7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21)
       (FStar.Pervasives.Native.tuple7 @u1 @u2 @u3 @u4 @u5 @u6 @u7 @x8 @x9 @x10 @x11 @x12 @x13 @x14)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple7@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple7@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (= 235 (Term_constr_id (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)))
    :pattern ((FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid fresh_token_FStar.Pervasives.Native.tuple7@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple7@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple7 @u2 @u3 @u4 @u5 @u6 @u7 @u8 @x9 @x10 @x11 @x12 @x13 @x14 @x15))
     (and
      (is-FStar.Pervasives.Native.Mktuple7 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple7_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple7_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple7_@2 @x1))
      (= @u5 (FStar.Pervasives.Native.Mktuple7_@3 @x1))
      (= @u6 (FStar.Pervasives.Native.Mktuple7_@4 @x1))
      (= @u7 (FStar.Pervasives.Native.Mktuple7_@5 @x1))
      (= @u8 (FStar.Pervasives.Native.Mktuple7_@6 @x1))
      (= @x9 (FStar.Pervasives.Native.Mktuple7_@_a @x1))
      (= @x10 (FStar.Pervasives.Native.Mktuple7_@_b @x1))
      (= @x11 (FStar.Pervasives.Native.Mktuple7_@_c @x1))
      (= @x12 (FStar.Pervasives.Native.Mktuple7_@_d @x1))
      (= @x13 (FStar.Pervasives.Native.Mktuple7_@_e @x1))
      (= @x14 (FStar.Pervasives.Native.Mktuple7_@_f @x1))
      (= @x15 (FStar.Pervasives.Native.Mktuple7_@_g @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple7 @u2 @u3 @u4 @u5 @u6 @u7 @u8 @x9 @x10 @x11 @x12 @x13 @x14 @x15)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple7))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple7))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,15-71,17); use=FStar.Pervasives.Native.fst(71,15-71,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_3c511e7ac127027f8dd25cdd4f67f10a @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,25-71,27); use=FStar.Pervasives.Native.fst(71,25-71,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_692abbfa37912fef8a95d49a9f63e9c2 @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,35-71,37); use=FStar.Pervasives.Native.fst(71,35-71,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_0bc39441e026d37af6f6f0689d1da667 @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,45-71,47); use=FStar.Pervasives.Native.fst(71,45-71,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_2f3f498e287452dcdd95cfd4cfd9118c @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,55-71,57); use=FStar.Pervasives.Native.fst(71,55-71,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_887385eb68eda5f64082ac0c24a0b62e @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,65-71,67); use=FStar.Pervasives.Native.fst(71,65-71,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_e0c03268b7b65792d9d344e9d70e744a @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,75-71,77); use=FStar.Pervasives.Native.fst(71,75-71,77)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! (HasType
     (FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
     (Tm_arrow_f6a789b727f4805f88edb718c497c0bc @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
  :named function_token_typing_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
     :pattern ((FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.1))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term))
    (! (IsTotFun
      (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8))
     :pattern
      ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.2))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8)
       @x9))
     :pattern
      ((ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8)
        @x9))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.3))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8)
        @x9)
       @x10))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8)
         @x9)
        @x10))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.4))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7) @x8)
         @x9)
        @x10)
       @x11))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7)
           @x8)
          @x9)
         @x10)
        @x11))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.5))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term))
    (! (IsTotFun
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7)
           @x8)
          @x9)
         @x10)
        @x11)
       @x12))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.6))
   ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
   (forall
     ((@u0 Universe)
      (@u1 Universe)
      (@u2 Universe)
      (@u3 Universe)
      (@u4 Universe)
      (@u5 Universe)
      (@u6 Universe)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x7 (Tm_type @u0))
       (HasType @x8 (Tm_type @u1))
       (HasType @x9 (Tm_type @u2))
       (HasType @x10 (Tm_type @u3))
       (HasType @x11 (Tm_type @u4))
       (HasType @x12 (Tm_type @u5))
       (HasType @x13 (Tm_type @u6)))
      (HasType
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)
       (Tm_type (U_max (U_max (U_max (U_max (U_max (U_max @u0 @u6) @u5) @u4) @u3) @u2) @u1))))
     :pattern
      ((FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13))
     :qid kinding_FStar.Pervasives.Native.tuple7@tok.7)))
  :named kinding_FStar.Pervasives.Native.tuple7@tok))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,15-71,17); use=FStar.Pervasives.Native.fst(71,15-71,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_1 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,25-71,27); use=FStar.Pervasives.Native.fst(71,25-71,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_2 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,35-71,37); use=FStar.Pervasives.Native.fst(71,35-71,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_3 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_3))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,45-71,47); use=FStar.Pervasives.Native.fst(71,45-71,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_4 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_4))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_4))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,55-71,57); use=FStar.Pervasives.Native.fst(71,55-71,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_5 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_5))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_5))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,65-71,67); use=FStar.Pervasives.Native.fst(71,65-71,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___6
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_6 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_6))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_6))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,75-71,77); use=FStar.Pervasives.Native.fst(71,75-71,77)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___7
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (FStar.Pervasives.Native.Mktuple7_@_7 @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple7_@_7))
  :named proj_equation_FStar.Pervasives.Native.Mktuple7_@_7))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@0
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u0)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@1
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u1)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@2
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u2)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@3
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u3)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@4
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u4)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@5
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u5)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@6
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @u6)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@6))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@6))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_1
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x14)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_2
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x15)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_3
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x16)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_4
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x17)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_4))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_4))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_5
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x18)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_5))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_6
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x19)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_6))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_6))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_7
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x20)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_7))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_7))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_a
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x7)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_b
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x8)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_c
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x9)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_d
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x10)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_d))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_d))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_e
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x11)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_e))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_e))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_f
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x12)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_f))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_f))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple7_@_g
      (FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
     @x13)
    :pattern
     ((FStar.Pervasives.Native.Mktuple7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple7_@_g))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple7_@_g))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,4-71,12); use=FStar.Pervasives.Native.fst(71,4-71,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term)
     (@x26 Term)
     (@x27 Term)
     (@x28 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple7
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @u7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21)
      (FStar.Pervasives.Native.tuple7 @u1 @u2 @u3 @u4 @u5 @u6 @u7 @x22 @x23 @x24 @x25 @x26 @x27 @x28))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x16
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x17
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x18
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x19
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x20
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x21
        (FStar.Pervasives.Native.Mktuple7
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @u7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple7
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @u7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21)
       (FStar.Pervasives.Native.tuple7
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @u7
        @x22
        @x23
        @x24
        @x25
        @x26
        @x27
        @x28)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple7))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple7))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,15-71,17); use=FStar.Pervasives.Native.fst(71,15-71,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,15-71,17); use=FStar.Pervasives.Native.fst(71,15-71,17)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___1
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___1
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___1.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,25-71,27); use=FStar.Pervasives.Native.fst(71,25-71,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,25-71,27); use=FStar.Pervasives.Native.fst(71,25-71,27)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___2
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___2
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___2.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,35-71,37); use=FStar.Pervasives.Native.fst(71,35-71,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,35-71,37); use=FStar.Pervasives.Native.fst(71,35-71,37)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___3
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___3
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___3.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,45-71,47); use=FStar.Pervasives.Native.fst(71,45-71,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,45-71,47); use=FStar.Pervasives.Native.fst(71,45-71,47)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___4
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___4
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___4.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,55-71,57); use=FStar.Pervasives.Native.fst(71,55-71,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,55-71,57); use=FStar.Pervasives.Native.fst(71,55-71,57)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___5
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___5
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___5.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,65-71,67); use=FStar.Pervasives.Native.fst(71,65-71,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,65-71,67); use=FStar.Pervasives.Native.fst(71,65-71,67)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___6
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___6
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___6.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,75-71,77); use=FStar.Pervasives.Native.fst(71,75-71,77)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(71,75-71,77); use=FStar.Pervasives.Native.fst(71,75-71,77)
    (forall
      ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term) (@x14 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12)
         @x13)
        @x14)
       (FStar.Pervasives.Native.__proj__Mktuple7__item___7
        @u0
        @u1
        @u2
        @u3
        @u4
        @u5
        @u6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12)
          @x13)
         @x14))
      :pattern
       ((FStar.Pervasives.Native.__proj__Mktuple7__item___7
         @u0
         @u1
         @u2
         @u3
         @u4
         @u5
         @u6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14))
      :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___7.1))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6))
    :qid token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
  :named token_correspondence_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple7; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(70,5-70,11); use=FStar.Pervasives.Native.fst(70,5-70,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7)
           @x8)
          @x9)
         @x10)
        @x11)
       @x12)
      @x13)
     (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.Pervasives.Native.tuple7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6) @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13))
    :pattern
     ((FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13))
    :qid token_correspondence_FStar.Pervasives.Native.tuple7@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple7@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,15-71,17); use=FStar.Pervasives.Native.fst(71,15-71,17)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x7))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,25-71,27); use=FStar.Pervasives.Native.fst(71,25-71,27)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x8))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,35-71,37); use=FStar.Pervasives.Native.fst(71,35-71,37)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x9))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___3))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___4; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,45-71,47); use=FStar.Pervasives.Native.fst(71,45-71,47)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x10))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___4))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___5; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,55-71,57); use=FStar.Pervasives.Native.fst(71,55-71,57)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x11))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___5))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___6; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,65-71,67); use=FStar.Pervasives.Native.fst(71,65-71,67)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x12))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___6))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple7__item___7; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(71,75-71,77); use=FStar.Pervasives.Native.fst(71,75-71,77)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (implies
     (and
      (HasType @x7 (Tm_type @u0))
      (HasType @x8 (Tm_type @u1))
      (HasType @x9 (Tm_type @u2))
      (HasType @x10 (Tm_type @u3))
      (HasType @x11 (Tm_type @u4))
      (HasType @x12 (Tm_type @u5))
      (HasType @x13 (Tm_type @u6))
      (HasType
       @x14
       (FStar.Pervasives.Native.tuple7 @u0 @u1 @u2 @u3 @u4 @u5 @u6 @x7 @x8 @x9 @x10 @x11 @x12 @x13)))
     (HasType
      (FStar.Pervasives.Native.__proj__Mktuple7__item___7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14)
      @x13))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple7__item___7))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
; universe local constant
(declare-fun uu___75 () Universe)
; universe local constant
(declare-fun uu___76 () Universe)
; universe local constant
(declare-fun uu___77 () Universe)
; universe local constant
(declare-fun uu___78 () Universe)
; universe local constant
(declare-fun uu___79 () Universe)
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___1
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___1
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_062a6aff83ef46cab0c3857450e4ce90))
  :named @kick_partial_app_062a6aff83ef46cab0c3857450e4ce90))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_7c63110b81a700c217068b2970d77db3))
  :named @kick_partial_app_7c63110b81a700c217068b2970d77db3))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___2
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___2
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_3e789a5bdd215d93d51b4a617640697e))
  :named @kick_partial_app_3e789a5bdd215d93d51b4a617640697e))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_08a0152b21d12645bd62937a75b4a762))
  :named @kick_partial_app_08a0152b21d12645bd62937a75b4a762))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___3
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___3
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_8305961ab9ad04e40375512ca3820608))
  :named @kick_partial_app_8305961ab9ad04e40375512ca3820608))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_4c9bca9f8a0546a3c847ca64798df2ae))
  :named @kick_partial_app_4c9bca9f8a0546a3c847ca64798df2ae))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___4
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___4
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_6f96bd06d58dca68983fe5f15d83bef9))
  :named @kick_partial_app_6f96bd06d58dca68983fe5f15d83bef9))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_c534e0ee6835836c4e50207526daf42b))
  :named @kick_partial_app_c534e0ee6835836c4e50207526daf42b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___5
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___5
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_1d43cef69356f8659824555f9fa494ad))
  :named @kick_partial_app_1d43cef69356f8659824555f9fa494ad))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_b4a4d760f4c5a8b52bc941952b51ef05))
  :named @kick_partial_app_b4a4d760f4c5a8b52bc941952b51ef05))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___6
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___6
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_abc25dd68ed254d1af78e9059ec22549))
  :named @kick_partial_app_abc25dd68ed254d1af78e9059ec22549))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_31242eeb8a32edd9960f0a374176d09c))
  :named @kick_partial_app_31242eeb8a32edd9960f0a374176d09c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple7__item___7
      @u0
      @u1
      @u2
      @u3
      @u4
      @u5
      @u6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13
      @x14)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok @u0 @u1 @u2 @u3 @u4 @u5 @u6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      @x14))
    :pattern
     ((FStar.Pervasives.Native.__proj__Mktuple7__item___7
       @u0
       @u1
       @u2
       @u3
       @u4
       @u5
       @u6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14))
    :qid @kick_partial_app_ee4557379629f9d00719e14859841271))
  :named @kick_partial_app_ee4557379629f9d00719e14859841271))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2)
     (ApplyTT
      (ApplyTT (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok @u0) @x1)
      @x2))
    :pattern ((Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal @u0 @x1 @x2))
    :qid @kick_partial_app_1c02168ae9820a0095f0d460dc331633))
  :named @kick_partial_app_1c02168ae9820a0095f0d460dc331633))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (d: Type) (e: Type) (f: Type) (g: Type)
;   (d1: Pulse.Lib.NonInformative.non_informative a) (d2: Pulse.Lib.NonInformative.non_informative b)
;   (d3: Pulse.Lib.NonInformative.non_informative c) (d4: Pulse.Lib.NonInformative.non_informative d)
;   (d5: Pulse.Lib.NonInformative.non_informative e) (d6: Pulse.Lib.NonInformative.non_informative f)
;   (d7: Pulse.Lib.NonInformative.non_informative g).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b & c & d & e & f & g ==>
;     (forall (p: FStar.Ghost.erased (a & b & c & d & e & f & g)).
;         (* - Could not prove post-condition *)
;         (d1.reveal (FStar.Ghost.elift1 Mktuple7?._1 p),
;         d2.reveal (FStar.Ghost.elift1 Mktuple7?._2 p),
;         d3.reveal (FStar.Ghost.elift1 Mktuple7?._3 p),
;         d4.reveal (FStar.Ghost.elift1 Mktuple7?._4 p),
;         d5.reveal (FStar.Ghost.elift1 Mktuple7?._5 p),
;         d6.reveal (FStar.Ghost.elift1 Mktuple7?._6 p),
;         d7.reveal (FStar.Ghost.elift1 Mktuple7?._7 p)) ==
;         p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let non_informative_tuple7’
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
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___74))
       (HasType @x1 (Tm_type uu___75))
       (HasType @x2 (Tm_type uu___76))
       (HasType @x3 (Tm_type uu___77))
       (HasType @x4 (Tm_type uu___78))
       (HasType @x5 (Tm_type uu___79))
       (HasType @x6 (Tm_type uu___80))
       (HasType @x7 (Pulse.Lib.NonInformative.non_informative uu___74 @x0))
       (HasType @x8 (Pulse.Lib.NonInformative.non_informative uu___75 @x1))
       (HasType @x9 (Pulse.Lib.NonInformative.non_informative uu___76 @x2))
       (HasType @x10 (Pulse.Lib.NonInformative.non_informative uu___77 @x3))
       (HasType @x11 (Pulse.Lib.NonInformative.non_informative uu___78 @x4))
       (HasType @x12 (Pulse.Lib.NonInformative.non_informative uu___79 @x5))
       (HasType @x13 (Pulse.Lib.NonInformative.non_informative uu___80 @x6)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.NonInformative.fst(102,2-108,64)
      (forall ((@x14 Term))
       (! (implies
         (and
          (HasType
           @x14
           (Tm_type
            (U_max
             (U_max (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77) uu___76)
             uu___75)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.NonInformative.fst(102,2-108,64)
          (=
           @x14
           (FStar.Pervasives.Native.tuple7
            uu___74
            uu___75
            uu___76
            uu___77
            uu___78
            uu___79
            uu___80
            @x0
            @x1
            @x2
            @x3
            @x4
            @x5
            @x6)))
         ;; def=Pulse.Lib.NonInformative.fst(102,2-108,64); use=Pulse.Lib.NonInformative.fst(102,2-108,64)
         (forall ((@x15 Term))
          (! (implies
            (HasType
             @x15
             (FStar.Ghost.erased
              (U_max
               (U_max
                (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                uu___76)
               uu___75)
              (FStar.Pervasives.Native.tuple7
               uu___74
               uu___75
               uu___76
               uu___77
               uu___78
               uu___79
               uu___80
               @x0
               @x1
               @x2
               @x3
               @x4
               @x5
               @x6)))
            ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(102,21-108,62)
            (or
             label_1
             ;; def=Pulse.Lib.NonInformative.fsti(6,31-6,50); use=Pulse.Lib.NonInformative.fst(102,21-108,62)
             (=
              (FStar.Pervasives.Native.Mktuple7
               uu___74
               uu___75
               uu___76
               uu___77
               uu___78
               uu___79
               uu___80
               @x0
               @x1
               @x2
               @x3
               @x4
               @x5
               @x6
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___74)
                  @x0)
                 @x7)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___74
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x0
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___1@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___75)
                  @x1)
                 @x8)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___75
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___2@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___76)
                  @x2)
                 @x9)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___76
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x2
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___3@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___77)
                  @x3)
                 @x10)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___77
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x3
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___4@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___78)
                  @x4)
                 @x11)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___78
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x4
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___5@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___79)
                  @x5)
                 @x12)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___79
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x5
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___6@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (Pulse.Lib.NonInformative.__proj__Mknon_informative__item__reveal@tok uu___80)
                  @x6)
                 @x13)
                (FStar.Ghost.elift1
                 (U_max
                  (U_max
                   (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                   uu___76)
                  uu___75)
                 uu___80
                 (FStar.Pervasives.Native.tuple7
                  uu___74
                  uu___75
                  uu___76
                  uu___77
                  uu___78
                  uu___79
                  uu___80
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  @x5
                  @x6)
                 @x6
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.Pervasives.Native.__proj__Mktuple7__item___7@tok
                         uu___74
                         uu___75
                         uu___76
                         uu___77
                         uu___78
                         uu___79
                         uu___80)
                        @x0)
                       @x1)
                      @x2)
                     @x3)
                    @x4)
                   @x5)
                  @x6)
                 @x15)))
              (FStar.Ghost.reveal
               (U_max
                (U_max
                 (U_max (U_max (U_max (U_max uu___74 uu___80) uu___79) uu___78) uu___77)
                 uu___76)
                uu___75)
               (FStar.Pervasives.Native.tuple7
                uu___74
                uu___75
                uu___76
                uu___77
                uu___78
                uu___79
                uu___80
                @x0
                @x1
                @x2
                @x3
                @x4
                @x5
                @x6)
               @x15))))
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

; QUERY ID: (Pulse.Lib.NonInformative.non_informative_tuple7, 1)
; STATUS: unsat
