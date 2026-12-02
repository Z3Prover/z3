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

(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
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
(declare-fun Prims.has_type (Universe Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.subtype_of (Universe Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_84ae287943d50d5ed920108e333b4a0d (Term Universe Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; Equation for Prims.subtype_of
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Prims.subtype_of @u0 @u1 @x2 @x3)
     (Prims.l_Forall @u0 @x2 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x2 @u0 @u1 @x3)))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid defn_equation_Prims.subtype_of))
  :named defn_equation_Prims.subtype_of))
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
; Equation for Prims.subtype_of
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (Prims.subtype_of @u0 @u1 @x2 @x3))
     ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
     (forall ((@x4 Term))
      (! (implies (HasType @x4 @x2) (HasType @x4 @x3)) :qid equation_Prims.subtype_of.1)))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid equation_Prims.subtype_of))
  :named equation_Prims.subtype_of))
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
; interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u2 @u3 @x4) @x0)
     (Prims.has_type @u2 @u3 @x1 @x0 @x4))
    :pattern ((ApplyTT (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
  :named interpretation_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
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
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u0 @u2 @x3)))
     ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
     (forall ((@x4 Term))
      (! (implies (HasType @x4 @x1) (HasType @x4 @x3))
       :qid l_quant_interp_53a920840602ccc5937e6479e18890e9.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x1 @u0 @u2 @x3))))
    :qid l_quant_interp_53a920840602ccc5937e6479e18890e9))
  :named l_quant_interp_53a920840602ccc5937e6479e18890e9))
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
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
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
;;; Fact-ids: Name Prims.has_type; Namespace Prims
(assert
 (! ;; def=Prims.fst(260,5-260,13); use=Prims.fst(260,5-260,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2) (HasType @x4 (Tm_type @u1)))
     (HasType (Prims.has_type @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.has_type @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.has_type))
  :named typing_Prims.has_type))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,4-269,14); use=Prims.fst(269,4-269,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (Prims.subtype_of @u0 @u1 @x2 @x3) Prims.prop))
    :pattern ((Prims.subtype_of @u0 @u1 @x2 @x3))
    :qid typing_Prims.subtype_of))
  :named typing_Prims.subtype_of))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d
;;; Fact-ids: Name Prims.subtype_of; Namespace Prims
(assert
 (! ;; def=Prims.fst(269,31-269,60); use=Prims.fst(269,31-269,60)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_84ae287943d50d5ed920108e333b4a0d @x0 @u1 @u2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_84ae287943d50d5ed920108e333b4a0d @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
  :named typing_Tm_abs_84ae287943d50d5ed920108e333b4a0d))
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
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (b: Prims.squash (FStar.Nonempty.nonempty Type))
;   (any_result: Prims.squash (FStar.Nonempty.nonempty Type))
;   (any_result: Prims.prop).
;   Prims.subtype_of Type Type == any_result ==>
;   (forall (any_result: Type0).
;       Prims.squash (Prims.subtype_of Type Type) == any_result ==> FStar.Nonempty.nonempty Type)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let raisable’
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
   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
   (forall ((@x0 Term))
    (! (implies
      (HasType
       @x0
       (Prims.squash (FStar.Nonempty.nonempty (U_max (U_succ a) (U_succ b)) (Tm_type (U_max a b)))))
      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (Prims.squash
           (FStar.Nonempty.nonempty (U_max (U_succ a) (U_succ b)) (Tm_type (U_max a b)))))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.prop)
             ;; def=Prims.fst(134,13-134,14); use=Prims.fst(134,13-134,14)
             (=
              (Prims.subtype_of
               (U_max (U_succ a) (U_succ b))
               (U_succ b)
               (Tm_type (U_max a b))
               (Tm_type b))
              @x2))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 (Tm_type U_zero))
                ;; def=Pulse.Lib.Raise.fst(21,15-25,3); use=Pulse.Lib.Raise.fst(21,15-25,3)
                (=
                 (Prims.squash
                  (Prims.subtype_of
                   (U_max (U_succ a) (U_succ b))
                   (U_succ b)
                   (Tm_type (U_max a b))
                   (Tm_type b)))
                 @x3))
               ;; def=Pulse.Lib.Raise.fst(21,25-21,52); use=Pulse.Lib.Raise.fst(22,2-25,3)
               (or
                label_1
                ;; def=Pulse.Lib.Raise.fst(21,25-21,52); use=Pulse.Lib.Raise.fst(22,2-25,3)
                (Valid
                 ;; def=Pulse.Lib.Raise.fst(21,25-21,52); use=Pulse.Lib.Raise.fst(22,2-25,3)
                 (FStar.Nonempty.nonempty (U_max (U_succ a) (U_succ b)) (Tm_type (U_max a b))))))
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

; QUERY ID: (Pulse.Lib.Raise.raisable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Raise.raisable (Universe Universe) Term)
(declare-fun Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 (Universe Universe) Term)
; Equation for Pulse.Lib.Raise.raisable
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(21,4-21,12); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (=
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Prims.squash
      (Prims.subtype_of
       (U_max (U_succ @u1) (U_succ @u0))
       (U_succ @u1)
       (Tm_type (U_max @u1 @u0))
       (Tm_type @u1))))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid equation_Pulse.Lib.Raise.raisable))
  :named equation_Pulse.Lib.Raise.raisable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(21,4-21,12); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u1 @u0))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid function_token_typing_Pulse.Lib.Raise.raisable))
  :named function_token_typing_Pulse.Lib.Raise.raisable))
; haseq for Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))))
    :qid haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fst(21,4-21,12)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fst(21,4-21,12)
       (FStar.Nonempty.nonempty (U_max (U_succ @u2) (U_succ @u3)) (Tm_type (U_max @u2 @u3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(21,4-21,12); use=Pulse.Lib.Raise.fst(21,4-21,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u1 @u0))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid typing_Pulse.Lib.Raise.raisable))
  :named typing_Pulse.Lib.Raise.raisable))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Pulse.Lib.Raise.raisable) (y: Pulse.Lib.Raise.raisable).
;   (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raisable_subsingleton’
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
      (and (HasType @x0 (Pulse.Lib.Raise.raisable a b)) (HasType @x1 (Pulse.Lib.Raise.raisable a b)))
      ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fst(27,32-27,34)
      (or
       label_1
       ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fst(27,32-27,34)
       (= @x0 @x1)))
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

; QUERY ID: (Pulse.Lib.Raise.raisable_subsingleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.subtype_of Type Type
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let raisable_inst’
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
   ;; def=Pulse.Lib.Raise.fst(24,4-24,44); use=Pulse.Lib.Raise.fst(29,20-29,22)
   (or
    label_1
    ;; def=Pulse.Lib.Raise.fst(24,4-24,44); use=Pulse.Lib.Raise.fst(29,20-29,22)
    (Valid
     ;; def=Pulse.Lib.Raise.fst(24,4-24,44); use=Pulse.Lib.Raise.fst(29,20-29,22)
     (Prims.subtype_of
      (U_max (U_succ a) (U_succ b))
      (U_max (U_succ a) (U_succ b))
      (Tm_type (U_max a b))
      (Tm_type (U_max a b))))))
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

; QUERY ID: (Pulse.Lib.Raise.raisable_inst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9bc001411f9dab221ee43bb9f34b86fb (Universe Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(31,48-31,62)
      (Valid
       ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(31,48-31,62)
       (Prims.subtype_of @u3 @u2 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; haseq for Tm_refine_9bc001411f9dab221ee43bb9f34b86fb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2))))
    :qid haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
; Encoding query formula : forall (a: Type) (b: Type{Prims.subtype_of a b}) (x: a).
;   (* - Could not prove post-condition *) Prims.has_type x b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_subtype’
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
       (HasType @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb b a @x0))
       (HasType @x2 @x0))
      ;; def=Pulse.Lib.Raise.fst(31,67-31,68); use=Pulse.Lib.Raise.fst(31,79-31,80)
      (or label_1 (HasType @x2 @x1)))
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

; QUERY ID: (Pulse.Lib.Raise.elim_subtype, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Pulse.Lib.Raise.raisable) (t: Type).
;   (* - Could not prove post-condition *) Prims.subtype_of Type Type
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raise_t’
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
      (and (HasType @x0 (Pulse.Lib.Raise.raisable a b)) (HasType @x1 (Tm_type a)))
      ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(33,4-33,11)
      (or
       label_1
       ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(33,16-33,50)
       (Valid
        ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(33,16-33,50)
        (Prims.subtype_of (U_max (U_succ a) (U_succ b)) (U_succ b) (Tm_type (U_max a b)) (Tm_type b)))))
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

; QUERY ID: (Pulse.Lib.Raise.raise_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Universe.downgrade_val (Universe Universe Term Term) Term)
(declare-fun FStar.Universe.raise_t (Universe Universe Term) Term)
(declare-fun FStar.Universe.raise_val (Universe Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Raise.downgrade_val (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Raise.elim_subtype (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Raise.raise_t (Universe Universe Term Term) Term)
(declare-fun Pulse.Lib.Raise.raise_val (Universe Universe Term Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9bc001411f9dab221ee43bb9f34b86fb (Universe Universe Term) Term)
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
; Equation for Pulse.Lib.Raise.downgrade_val
;;; Fact-ids: Name Pulse.Lib.Raise.downgrade_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(36,4-36,17); use=Pulse.Lib.Raise.fst(36,4-36,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4)
     (FStar.Universe.downgrade_val @u0 @u1 @x2 @x4))
    :pattern ((Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Raise.downgrade_val))
  :named equation_Pulse.Lib.Raise.downgrade_val))
; Equation for Pulse.Lib.Raise.elim_subtype
;;; Fact-ids: Name Pulse.Lib.Raise.elim_subtype; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,4-31,16); use=Pulse.Lib.Raise.fst(31,4-31,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Raise.elim_subtype @u0 @u1 @x2 @x3 @x4) @x4)
    :pattern ((Pulse.Lib.Raise.elim_subtype @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Raise.elim_subtype))
  :named equation_Pulse.Lib.Raise.elim_subtype))
; Equation for Pulse.Lib.Raise.raise_t
;;; Fact-ids: Name Pulse.Lib.Raise.raise_t; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(33,4-33,11); use=Pulse.Lib.Raise.fst(33,4-33,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3)
     (Pulse.Lib.Raise.elim_subtype
      (U_max (U_succ @u1) (U_succ @u0))
      (U_succ @u1)
      (Tm_type (U_max @u1 @u0))
      (Tm_type @u1)
      (FStar.Universe.raise_t @u0 @u1 @x3)))
    :pattern ((Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))
    :qid equation_Pulse.Lib.Raise.raise_t))
  :named equation_Pulse.Lib.Raise.raise_t))
; Equation for Pulse.Lib.Raise.raise_val
;;; Fact-ids: Name Pulse.Lib.Raise.raise_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(35,4-35,13); use=Pulse.Lib.Raise.fst(35,4-35,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4) (FStar.Universe.raise_val @u0 @u1 @x2 @x4))
    :pattern ((Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Raise.raise_val))
  :named equation_Pulse.Lib.Raise.raise_val))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_9bc001411f9dab221ee43bb9f34b86fb
;;; Fact-ids: Name Pulse.Lib.Raise.elim_subtype; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2))))
    :qid haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named haseqTm_refine_9bc001411f9dab221ee43bb9f34b86fb))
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
; Lemma: FStar.Universe.downgrade_val_raise_val
;;; Fact-ids: Name FStar.Universe.downgrade_val_raise_val; Namespace FStar.Universe
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     ;; def=FStar.Universe.fsti(37,2-37,44); use=FStar.Universe.fsti(37,2-37,44)
     (= (FStar.Universe.downgrade_val @u0 @u1 @x2 (FStar.Universe.raise_val @u0 @u1 @x2 @x3)) @x3))
    :pattern ((FStar.Universe.downgrade_val @u0 @u1 @x2 (FStar.Universe.raise_val @u0 @u1 @x2 @x3)))
    :qid lemma_FStar.Universe.downgrade_val_raise_val))
  :named lemma_FStar.Universe.downgrade_val_raise_val))
; Lemma: FStar.Universe.raise_val_downgrade_val
;;; Fact-ids: Name FStar.Universe.raise_val_downgrade_val; Namespace FStar.Universe
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (FStar.Universe.raise_t @u0 @u1 @x2)))
     ;; def=FStar.Universe.fsti(44,2-44,36); use=FStar.Universe.fsti(44,2-44,36)
     (= (FStar.Universe.raise_val @u0 @u1 @x2 (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3)) @x3))
    :pattern ((FStar.Universe.raise_val @u0 @u1 @x2 (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3)))
    :qid lemma_FStar.Universe.raise_val_downgrade_val))
  :named lemma_FStar.Universe.raise_val_downgrade_val))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Raise.elim_subtype; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(31,48-31,62)
      (Valid
       ;; def=Pulse.Lib.Raise.fst(31,48-31,62); use=Pulse.Lib.Raise.fst(31,48-31,62)
       (Prims.subtype_of @u3 @u2 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u2 @u3 @x4)))
    :qid refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_interpretation_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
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
;;; Fact-ids: Name Pulse.Lib.Raise.elim_subtype; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,32-31,65); use=Pulse.Lib.Raise.fst(31,32-31,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u0 @u1 @x2) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
  :named refinement_kinding_Tm_refine_9bc001411f9dab221ee43bb9f34b86fb))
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
;;; Fact-ids: Name FStar.Universe.downgrade_val; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(31,4-31,17); use=FStar.Universe.fsti(31,4-31,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (FStar.Universe.raise_t @u0 @u1 @x2)))
     (HasType (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3) @x2))
    :pattern ((FStar.Universe.downgrade_val @u0 @u1 @x2 @x3))
    :qid typing_FStar.Universe.downgrade_val))
  :named typing_FStar.Universe.downgrade_val))
; free var typing
;;; Fact-ids: Name FStar.Universe.raise_t; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(25,4-25,11); use=FStar.Universe.fsti(25,4-25,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasType @x2 (Tm_type @u0))
     (HasType (FStar.Universe.raise_t @u0 @u1 @x2) (Tm_type (U_max @u0 @u1))))
    :pattern ((FStar.Universe.raise_t @u0 @u1 @x2))
    :qid typing_FStar.Universe.raise_t))
  :named typing_FStar.Universe.raise_t))
; free var typing
;;; Fact-ids: Name FStar.Universe.raise_val; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(28,4-28,13); use=FStar.Universe.fsti(28,4-28,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     (HasType (FStar.Universe.raise_val @u0 @u1 @x2 @x3) (FStar.Universe.raise_t @u0 @u1 @x2)))
    :pattern ((FStar.Universe.raise_val @u0 @u1 @x2 @x3))
    :qid typing_FStar.Universe.raise_val))
  :named typing_FStar.Universe.raise_val))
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
;;; Fact-ids: Name Pulse.Lib.Raise.downgrade_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(36,4-36,17); use=Pulse.Lib.Raise.fst(36,4-36,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)))
     (HasType (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Raise.downgrade_val))
  :named typing_Pulse.Lib.Raise.downgrade_val))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.elim_subtype; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(31,4-31,16); use=Pulse.Lib.Raise.fst(31,4-31,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_refine_9bc001411f9dab221ee43bb9f34b86fb @u1 @u0 @x2))
      (HasType @x4 @x2))
     (HasType (Pulse.Lib.Raise.elim_subtype @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((Pulse.Lib.Raise.elim_subtype @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Raise.elim_subtype))
  :named typing_Pulse.Lib.Raise.elim_subtype))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raise_t; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(33,4-33,11); use=Pulse.Lib.Raise.fst(33,4-33,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Pulse.Lib.Raise.raisable @u0 @u1)) (HasType @x3 (Tm_type @u0)))
     (HasType (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3) (Tm_type @u1)))
    :pattern ((Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))
    :qid typing_Pulse.Lib.Raise.raise_t))
  :named typing_Pulse.Lib.Raise.raise_t))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raise_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fst(35,4-35,13); use=Pulse.Lib.Raise.fst(35,4-35,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 @x2))
     (HasType
      (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4)
      (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)))
    :pattern ((Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Raise.raise_val))
  :named typing_Pulse.Lib.Raise.raise_val))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (_: Pulse.Lib.Raise.raisable) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Raise.downgrade_val (Pulse.Lib.Raise.raise_val x) == x ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Universe.downgrade_val (FStar.Universe.raise_val x) == x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let downgrade_val_raise_val’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (Pulse.Lib.Raise.raisable a b)) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Raise.fst(38,32-38,67)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.Raise.fsti(46,8-46,42); use=Pulse.Lib.Raise.fst(38,32-38,67)
              (or
               label_2
               ;; def=Pulse.Lib.Raise.fsti(46,8-46,42); use=Pulse.Lib.Raise.fst(38,32-38,67)
               (=
                (Pulse.Lib.Raise.downgrade_val
                 a
                 b
                 @x0
                 @x1
                 (Pulse.Lib.Raise.raise_val a b @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Raise.fst(38,32-38,67)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Universe.fsti(37,2-37,44); use=Pulse.Lib.Raise.fst(38,34-38,57)
             (= (FStar.Universe.downgrade_val a b @x0 (FStar.Universe.raise_val a b @x0 @x2)) @x2))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(38,32-38,67)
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

; QUERY ID: (Pulse.Lib.Raise.downgrade_val_raise_val, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.Raise.downgrade_val_raise_val
;;; Fact-ids: Name Pulse.Lib.Raise.downgrade_val_raise_val; Namespace Pulse.Lib.Raise
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 @x2))
     ;; def=Pulse.Lib.Raise.fsti(46,8-46,42); use=Pulse.Lib.Raise.fst(38,4-38,27)
     (=
      (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
      @x4))
    :pattern ((Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
    :qid lemma_Pulse.Lib.Raise.downgrade_val_raise_val))
  :named lemma_Pulse.Lib.Raise.downgrade_val_raise_val))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (_: Pulse.Lib.Raise.raisable) (x: Pulse.Lib.Raise.raise_t a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Raise.raise_val (Pulse.Lib.Raise.downgrade_val x) == x ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Universe.raise_val (FStar.Universe.downgrade_val x) == x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raise_val_downgrade_val’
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
       (HasType @x1 (Pulse.Lib.Raise.raisable a b))
       (HasType @x2 (Pulse.Lib.Raise.raise_t a b @x1 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Raise.fst(39,32-39,67)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.Raise.fsti(49,8-49,42); use=Pulse.Lib.Raise.fst(39,32-39,67)
              (or
               label_2
               ;; def=Pulse.Lib.Raise.fsti(49,8-49,42); use=Pulse.Lib.Raise.fst(39,32-39,67)
               (=
                (Pulse.Lib.Raise.raise_val
                 a
                 b
                 @x0
                 @x1
                 (Pulse.Lib.Raise.downgrade_val a b @x0 @x1 @x2))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Raise.fst(39,32-39,67)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Universe.fsti(44,2-44,36); use=Pulse.Lib.Raise.fst(39,34-39,57)
             (= (FStar.Universe.raise_val a b @x0 (FStar.Universe.downgrade_val a b @x0 @x2)) @x2))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Raise.fst(39,32-39,67)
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

; QUERY ID: (Pulse.Lib.Raise.raise_val_downgrade_val, 1)
; STATUS: unsat
