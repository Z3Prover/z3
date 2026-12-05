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

; Constructor
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.uu___is_Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.exn () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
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
; Assumption: FStar.Pervasives.either__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.either__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.either__uu___haseq.1))
    :qid assumption_FStar.Pervasives.either__uu___haseq))
  :named assumption_FStar.Pervasives.either__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 441 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (= 329 (Term_constr_id Prims.exn)) :named constructor_distinct_Prims.exn))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inl@tok))
  :named data_typing_intro_FStar.Pervasives.Inl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inr@tok))
  :named data_typing_intro_FStar.Pervasives.Inr@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inl @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inl))
  :named disc_equation_FStar.Pervasives.Inl))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inr @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inr))
  :named disc_equation_FStar.Pervasives.Inr))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named function_token_typing_Prims.exn))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.either@tok @u0 @u1))
     :pattern ((FStar.Pervasives.either@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.either@tok))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.either@tok.1))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.either @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.either@tok.2)))
  :named kinding_FStar.Pervasives.either@tok))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inl))
  :named subterm_ordering_FStar.Pervasives.Inl))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inr))
  :named subterm_ordering_FStar.Pervasives.Inr))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.either@tok))
  :named token_correspondence_FStar.Pervasives.either@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inl))
  :named typing_FStar.Pervasives.uu___is_Inl))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inr))
  :named typing_FStar.Pervasives.uu___is_Inr))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
; free var typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named typing_Prims.exn))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___152 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(42,18-42,32); use=FStar.FunctionalExtensionality.fst(42,18-42,32)
  (forall ((@u0 Universe))
   (! ;; def=FStar.FunctionalExtensionality.fst(42,18-42,32); use=FStar.FunctionalExtensionality.fst(42,18-42,32)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed))
  :named non_total_function_typing_Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed))
(declare-fun Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(42,30-42,42); use=FStar.FunctionalExtensionality.fst(42,39-42,52)
  (forall ((@u0 Universe))
   (! ;; def=FStar.FunctionalExtensionality.fst(42,30-42,42); use=FStar.FunctionalExtensionality.fst(42,39-42,52)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f))
  :named non_total_function_typing_Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f))



; Encoding query formula : forall ('a: Type)
;   (f: (_: Prims.unit -> FStar.Tactics.Effect.Tac 'a))
;   (h: (_: Prims.exn -> FStar.Tactics.Effect.Tac 'a)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: 'a -> Prims.prop)).
;     (forall (r: 'a). p r) ==>
;     (forall (k: (_: 'a -> Prims.prop)).
;         (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (r: FStar.Pervasives.either Prims.exn 'a) (k: (_: 'a -> Prims.prop)).
;             (forall (r: 'a). {:pattern Prims.guard_free (k r)} k r) ==>
;             ~(Inl? r) /\ ~(Inr? r) ==> Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let try_with’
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
       (HasType @x0 (Tm_type uu___152))
       (HasType @x1 (Non_total_Tm_arrow_76ba80baf96cd4cc0e5ea8140f9fc2ed @x0))
       (HasType @x2 (Non_total_Tm_arrow_3fef6dcc3cd5498e6dc5516aaf22944f @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___152))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
          (forall ((@x4 Term))
           (! (implies
             (or label_1 (HasType @x4 @x0))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___152))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.FunctionalExtensionality.fst(43,10-43,15)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (FStar.Pervasives.either U_zero uu___152 Prims.exn @x0))
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___152))
                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
                   (forall ((@x7 Term))
                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
                     (Valid
                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.FunctionalExtensionality.fst(43,4-45,16)
                      (ApplyTT @x6 @x7))
                     :pattern ((ApplyTT @x6 @x7))
                     :qid @query.7))
                   ;; def=FStar.FunctionalExtensionality.fst(43,10-43,17); use=FStar.FunctionalExtensionality.fst(43,10-43,17)
                   (not
                    ;; def=FStar.FunctionalExtensionality.fst(43,10-43,17); use=FStar.FunctionalExtensionality.fst(43,10-43,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl U_zero uu___152 Prims.exn @x0 @x5)))
                   ;; def=FStar.FunctionalExtensionality.fst(43,10-43,17); use=FStar.FunctionalExtensionality.fst(43,10-43,17)
                   (not
                    ;; def=FStar.FunctionalExtensionality.fst(43,10-43,17); use=FStar.FunctionalExtensionality.fst(43,10-43,17)
                    (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr U_zero uu___152 Prims.exn @x0 @x5))))
                  label_2)
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (FStar.FunctionalExtensionality.try_with, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_511f8c58a184d1fc31be3e971b3dc677 (Term Term Universe Universe Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for FStar.FunctionalExtensionality.on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(20,4-20,13); use=FStar.FunctionalExtensionality.fst(20,4-20,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
     (Tm_abs_511f8c58a184d1fc31be3e971b3dc677 @x2 @x3 @u0 @u1 @x4))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.on_domain))
  :named equation_FStar.FunctionalExtensionality.on_domain))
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
; interpretation_Tm_abs_511f8c58a184d1fc31be3e971b3dc677
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(21,17-21,20); use=FStar.FunctionalExtensionality.fst(21,17-21,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_511f8c58a184d1fc31be3e971b3dc677 @x1 @x2 @u3 @u4 @x5) @x0)
     (ApplyTT @x5 @x0))
    :pattern ((ApplyTT (Tm_abs_511f8c58a184d1fc31be3e971b3dc677 @x1 @x2 @u3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_511f8c58a184d1fc31be3e971b3dc677))
  :named interpretation_Tm_abs_511f8c58a184d1fc31be3e971b3dc677))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fst(23,4-23,17)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fst(23,4-23,17)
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
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fst(26,4-26,25)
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
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(20,4-20,13); use=FStar.FunctionalExtensionality.fst(20,4-20,13)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_511f8c58a184d1fc31be3e971b3dc677
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(21,17-21,20); use=FStar.FunctionalExtensionality.fst(21,17-21,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_511f8c58a184d1fc31be3e971b3dc677 @x0 @x1 @u2 @u3 @x4)
     (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_511f8c58a184d1fc31be3e971b3dc677 @x0 @x1 @u2 @u3 @x4))
    :qid typing_Tm_abs_511f8c58a184d1fc31be3e971b3dc677))
  :named typing_Tm_abs_511f8c58a184d1fc31be3e971b3dc677))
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
(declare-fun uu___309 () Universe)
; universe local constant
(declare-fun uu___310 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (f: (x: a -> b x))
;   (g: (x: a -> b x))
;   (sq_feq: Prims.squash (FStar.FunctionalExtensionality.feq f g)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain a f == FStar.FunctionalExtensionality.on_domain a g ==>
;         p pure_result) ==>
;     (forall (return_val: Type).
;         return_val == (x: a -> b x) ==>
;         (forall (any_result: Prims.prop).
;             FStar.FunctionalExtensionality.on_domain a f ==
;             FStar.FunctionalExtensionality.on_domain a g ==
;             any_result ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.on_domain a f ==
;                 FStar.FunctionalExtensionality.on_domain a g ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extensionality_1’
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
       (HasType @x0 (Tm_type uu___309))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___310 uu___309))
       (HasType @x2 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___309 uu___310))
       (HasType @x3 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___309 uu___310))
       (HasType
        @x4
        (Prims.squash (FStar.FunctionalExtensionality.feq uu___309 uu___310 @x0 @x1 @x2 @x3))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fst(59,19-59,49); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fst(59,19-59,49); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
               (=
                (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x2)
                (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_type (U_max uu___309 uu___310)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
             (= @x6 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___309 uu___310)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.prop)
                ;; def=FStar.Tactics.Effect.fsti(165,22-165,23); use=FStar.FunctionalExtensionality.fst(60,4-63,26)
                (=
                 (Prims.eq2
                  (U_max uu___309 uu___310)
                  (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___309 uu___310)
                  (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x2)
                  (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x3))
                 @x7))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(60,4-60,10)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.unit)
                   ;; def=FStar.FunctionalExtensionality.fst(60,11-60,43); use=FStar.FunctionalExtensionality.fst(60,4-60,10)
                   (=
                    (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x2)
                    (FStar.FunctionalExtensionality.on_domain uu___309 uu___310 @x0 @x1 @x3)))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-60,10)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(60,4-60,10)
                   (ApplyTT @x5 @x8)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalExtensionality.extensionality_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___133 () Universe)
; universe local constant
(declare-fun uu___134 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun Tm_refine_5a62679ea7256850119c319d68beeeb5 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(67,7-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a62679ea7256850119c319d68beeeb5))
  :named refinement_kinding_Tm_refine_5a62679ea7256850119c319d68beeeb5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(67,7-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
       (and
        ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
        (Valid
         ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
         (FStar.FunctionalExtensionality.feq @u2 @u3 @x4 @x5 @x6 @x7))
        ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.unit)
            ;; def=FStar.FunctionalExtensionality.fst(68,22-68,52); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
            (=
             (FStar.FunctionalExtensionality.on_domain @u2 @u3 @x4 @x5 @x6)
             (FStar.FunctionalExtensionality.on_domain @u2 @u3 @x4 @x5 @x7)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
            (= @x8 @x1)))
          :qid refinement_interpretation_Tm_refine_5a62679ea7256850119c319d68beeeb5.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5a62679ea7256850119c319d68beeeb5))
  :named refinement_interpretation_Tm_refine_5a62679ea7256850119c319d68beeeb5))
; haseq for Tm_refine_5a62679ea7256850119c319d68beeeb5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(67,7-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5a62679ea7256850119c319d68beeeb5))
  :named haseqTm_refine_5a62679ea7256850119c319d68beeeb5))
; f: (x: a -> b x) -> g: (x: a -> b x)   -> Lemma (requires feq f g) (ensures on_domain a f == on_domain a g) [SMTPat (feq f g)]
(declare-fun Tm_arrow_71dae549cf74269415fc211a664f6d7d (Universe Universe Term Term) Term)
; kinding_Tm_arrow_71dae549cf74269415fc211a664f6d7d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(65,19-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_71dae549cf74269415fc211a664f6d7d))
  :named kinding_Tm_arrow_71dae549cf74269415fc211a664f6d7d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(65,19-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u2 @u3 @x4 @x5)))
    :qid FStar.FunctionalExtensionality_pre_typing_Tm_arrow_71dae549cf74269415fc211a664f6d7d))
  :named FStar.FunctionalExtensionality_pre_typing_Tm_arrow_71dae549cf74269415fc211a664f6d7d))
; interpretation_Tm_arrow_71dae549cf74269415fc211a664f6d7d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(65,19-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.FunctionalExtensionality.fst(65,19-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
          (Valid
           ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
           (FStar.FunctionalExtensionality.feq @u1 @u2 @x3 @x4 @x5 @x6))
          (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x3 @x4 @u1 @u2))
          (HasType @x6 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x3 @x4 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_5a62679ea7256850119c319d68beeeb5 @u1 @u2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_71dae549cf74269415fc211a664f6d7d.1))
      (IsTotFun @x0)
      ;; def=FStar.FunctionalExtensionality.fst(65,19-69,37); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x3 @x4 @u1 @u2))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_71dae549cf74269415fc211a664f6d7d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71dae549cf74269415fc211a664f6d7d @u1 @u2 @x3 @x4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_71dae549cf74269415fc211a664f6d7d))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_71dae549cf74269415fc211a664f6d7d))


; Encoding query formula : forall (a: Type) (b: (_: a -> Type)) (f: (x: a -> b x)) (g: (x: a -> b x)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.FunctionalExtensionality.feq f g <==>
;           FStar.FunctionalExtensionality.on_domain a f ==
;           FStar.FunctionalExtensionality.on_domain a g) ==>
;         p pure_result) ==>
;     (forall (f: (x: a -> b x)) (g: (x: a -> b x)).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           FStar.FunctionalExtensionality.feq f g /\
;           (forall (pure_result: Prims.unit).
;               FStar.FunctionalExtensionality.on_domain a f ==
;               FStar.FunctionalExtensionality.on_domain a g ==>
;               p pure_result) ==>
;           FStar.FunctionalExtensionality.feq f g /\
;           (forall (any_result: Prims.unit) (pure_result: Prims.unit).
;               FStar.FunctionalExtensionality.on_domain a f ==
;               FStar.FunctionalExtensionality.on_domain a g ==>
;               p pure_result)) /\
;     (forall (any_result:
;         (f: (x: a -> b x) -> g: (x: a -> b x)
;             -> FStar.Pervasives.Lemma (requires FStar.FunctionalExtensionality.feq f g)
;                 (ensures
;                   FStar.FunctionalExtensionality.on_domain a f ==
;                   FStar.FunctionalExtensionality.on_domain a g)
;                 [SMTPat (FStar.FunctionalExtensionality.feq f g)])).
;         (forall (f: (x: a -> b x)) (g: (x: a -> b x)).
;             {:pattern FStar.FunctionalExtensionality.feq f g}
;             FStar.FunctionalExtensionality.feq f g ==>
;             FStar.FunctionalExtensionality.on_domain a f ==
;             FStar.FunctionalExtensionality.on_domain a g) ==>
;         (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extensionality’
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
       (HasType @x0 (Tm_type uu___133))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___134 uu___133))
       (HasType @x2 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134))
       (HasType @x3 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
               (iff
                ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
                (Valid
                 ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
                 (FStar.FunctionalExtensionality.feq uu___133 uu___134 @x0 @x1 @x2 @x3))
                ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
                (=
                 (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x2)
                 (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
         (and
          ;; def=FStar.FunctionalExtensionality.fst(66,3-72,6); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
          (forall ((@x5 Term) (@x6 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134))
              (HasType @x6 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134)))
             ;; def=Prims.fst(373,4-373,44); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                 (Valid
                  ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                  (FStar.FunctionalExtensionality.feq uu___133 uu___134 @x0 @x1 @x5 @x6))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x8 Prims.unit))
                     ;; def=FStar.FunctionalExtensionality.fst(68,22-68,52); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                     (or
                      label_4
                      ;; def=FStar.FunctionalExtensionality.fst(68,22-68,52); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                      (=
                       (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x5)
                       (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x6))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                     (ApplyTT @x7 @x8)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                      (ApplyTT @x7 @x8)))
                   :qid @query.5)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                (and
                 ;; def=FStar.FunctionalExtensionality.fst(58,38-58,47); use=FStar.FunctionalExtensionality.fst(70,32-70,34)
                 (or
                  label_5
                  ;; def=FStar.FunctionalExtensionality.fst(58,38-58,47); use=FStar.FunctionalExtensionality.fst(70,32-70,34)
                  (Valid
                   ;; def=FStar.FunctionalExtensionality.fst(58,38-58,47); use=FStar.FunctionalExtensionality.fst(70,32-70,34)
                   (FStar.FunctionalExtensionality.feq uu___133 uu___134 @x0 @x1 @x5 @x6)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(70,7-70,34)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 Prims.unit)
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(70,7-70,23)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.FunctionalExtensionality.fst(59,19-59,49); use=FStar.FunctionalExtensionality.fst(70,7-70,23)
                        (=
                         (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x5)
                         (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x6)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(70,7-70,23)
                        (ApplyTT @x7 @x9)))
                      :qid @query.7)))
                   :qid @query.6))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_arrow_71dae549cf74269415fc211a664f6d7d uu___133 uu___134 @x0 @x1))
              ;; def=FStar.FunctionalExtensionality.fst(66,3-72,6); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134))
                  (HasType @x7 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 uu___133 uu___134))
                  ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(67,23-67,36)
                  (Valid
                   ;; def=FStar.FunctionalExtensionality.fst(67,23-67,36); use=FStar.FunctionalExtensionality.fst(67,23-67,36)
                   (FStar.FunctionalExtensionality.feq uu___133 uu___134 @x0 @x1 @x6 @x7)))
                 ;; def=FStar.FunctionalExtensionality.fst(68,22-68,52); use=FStar.FunctionalExtensionality.fst(68,22-68,52)
                 (=
                  (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x6)
                  (FStar.FunctionalExtensionality.on_domain uu___133 uu___134 @x0 @x1 @x7)))
                :pattern ((FStar.FunctionalExtensionality.feq uu___133 uu___134 @x0 @x1 @x6 @x7))
                :qid @query.9)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalExtensionality.fst(66,3-72,6)
                 (ApplyTT @x4 @x6)))
               :qid @query.10)))
            :qid @query.8))))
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

; QUERY ID: (FStar.FunctionalExtensionality.extensionality, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq_g (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain_g (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d (Term Term Universe Universe Term) Term)
; x: a -> Prims.GTot (b x)
(declare-fun Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 (Term Term Universe Universe) Term)
; interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x1 @x2 @u3 @u4))
     ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x1 @x2 @u3 @u4)))
    :qid
     FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
  :named
   FStar.FunctionalExtensionality_interpretation_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
; Equation for FStar.FunctionalExtensionality.feq_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq_g))
  :named defn_equation_FStar.FunctionalExtensionality.feq_g))
; Equation for FStar.FunctionalExtensionality.feq_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(147,2-147,46); use=FStar.FunctionalExtensionality.fsti(147,2-147,46)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(147,36-147,46); use=FStar.FunctionalExtensionality.fsti(147,36-147,46)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq_g.1)))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq_g))
  :named equation_FStar.FunctionalExtensionality.feq_g))
; Equation for FStar.FunctionalExtensionality.on_domain_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(77,4-77,15); use=FStar.FunctionalExtensionality.fst(77,4-77,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
     (Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d @x2 @x3 @u0 @u1 @x4))
    :pattern ((FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.on_domain_g))
  :named equation_FStar.FunctionalExtensionality.on_domain_g))
; interpretation_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(78,17-78,20); use=FStar.FunctionalExtensionality.fst(78,17-78,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d @x1 @x2 @u3 @u4 @x5) @x0)
     (ApplyTT @x5 @x0))
    :pattern ((ApplyTT (Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d @x1 @x2 @u3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d))
  :named interpretation_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(146,4-146,9); use=FStar.FunctionalExtensionality.fsti(146,4-146,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq_g @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq_g))
  :named typing_FStar.FunctionalExtensionality.feq_g))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(77,4-77,15); use=FStar.FunctionalExtensionality.fst(77,4-77,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain_g))
  :named typing_FStar.FunctionalExtensionality.on_domain_g))
; typing_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(78,17-78,20); use=FStar.FunctionalExtensionality.fst(78,17-78,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d @x0 @x1 @u2 @u3 @x4)
     (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d @x0 @x1 @u2 @u3 @x4))
    :qid typing_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d))
  :named typing_Tm_abs_6c08d374aaa6a5e1ab594f0726103c5d))
(push) ;; push{1
; universe local constant
(declare-fun uu___89 () Universe)
; universe local constant
(declare-fun uu___90 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (b: (_: a -> Type)) (f: (x: a -> Prims.GTot (b x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.feq_g (FStar.FunctionalExtensionality.on_domain_g a f) f ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let feq_on_domain_g’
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
       (HasType @x0 (Tm_type uu___89))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___90 uu___89))
       (HasType @x2 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___89 uu___90)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
               (Valid
                ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
                (FStar.FunctionalExtensionality.feq_g
                 uu___89
                 uu___90
                 @x0
                 @x1
                 (FStar.FunctionalExtensionality.on_domain_g uu___89 uu___90 @x0 @x1 @x2)
                 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(81,4-81,6)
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

; QUERY ID: (FStar.FunctionalExtensionality.feq_on_domain_g, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.FunctionalExtensionality.feq_on_domain_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fst(80,4-80,19)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(154,12-154,39); use=FStar.FunctionalExtensionality.fst(80,4-80,19)
      (FStar.FunctionalExtensionality.feq_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain_g))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain_g))
(push) ;; push{1
; universe local constant
(declare-fun uu___116 () Universe)
; universe local constant
(declare-fun uu___117 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (b: (_: a -> Type)) (f: (x: a -> Prims.GTot (b x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain_g a
;           (FStar.FunctionalExtensionality.on_domain_g a f) ==
;         FStar.FunctionalExtensionality.on_domain_g a f ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain_g a f ==
;         FStar.FunctionalExtensionality.on_domain_g a
;           (FStar.FunctionalExtensionality.on_domain_g a f) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let idempotence_on_domain_g’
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
       (HasType @x0 (Tm_type uu___116))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___117 uu___116))
       (HasType @x2 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___116 uu___117)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fsti(158,12-158,64); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fsti(158,12-158,64); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
               (=
                (FStar.FunctionalExtensionality.on_domain_g
                 uu___116
                 uu___117
                 @x0
                 @x1
                 (FStar.FunctionalExtensionality.on_domain_g uu___116 uu___117 @x0 @x1 @x2))
                (FStar.FunctionalExtensionality.on_domain_g uu___116 uu___117 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.FunctionalExtensionality.fst(84,16-84,70); use=FStar.FunctionalExtensionality.fst(84,4-84,15)
             (=
              (FStar.FunctionalExtensionality.on_domain_g uu___116 uu___117 @x0 @x1 @x2)
              (FStar.FunctionalExtensionality.on_domain_g
               uu___116
               uu___117
               @x0
               @x1
               (FStar.FunctionalExtensionality.on_domain_g uu___116 uu___117 @x0 @x1 @x2))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(84,4-84,70)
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

; QUERY ID: (FStar.FunctionalExtensionality.idempotence_on_domain_g, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.is_restricted_g (Universe Universe Term Term Term) Term)
; Equation for FStar.FunctionalExtensionality.is_restricted_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(162,4-162,19); use=FStar.FunctionalExtensionality.fsti(162,4-162,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted_g))
  :named equation_FStar.FunctionalExtensionality.is_restricted_g))
; kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(139,13-139,59); use=FStar.FunctionalExtensionality.fsti(139,44-139,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
  :named kinding_Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain_g
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain_g; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(158,12-158,64); use=FStar.FunctionalExtensionality.fst(83,4-83,27)
     (=
      (FStar.FunctionalExtensionality.on_domain_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain_g
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain_g @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain_g))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain_g))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted_g; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(162,4-162,19); use=FStar.FunctionalExtensionality.fsti(162,4-162,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted_g @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted_g))
  :named typing_FStar.FunctionalExtensionality.is_restricted_g))
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
; universe local constant
(declare-fun uu___46 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (b: (_: a -> Type)) (f: (x: a -> Prims.GTot (b x))).
;   (* - Could not prove post-condition *)
;   FStar.FunctionalExtensionality.is_restricted_g a (FStar.FunctionalExtensionality.on_domain_g a f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let on_dom_g’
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
       (HasType @x0 (Tm_type uu___45))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___46 uu___45))
       (HasType @x2 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___45 uu___46)))
      ;; def=FStar.FunctionalExtensionality.fsti(165,64-165,83); use=FStar.FunctionalExtensionality.fsti(179,81-179,96)
      (or
       label_1
       ;; def=FStar.FunctionalExtensionality.fsti(165,64-165,83); use=FStar.FunctionalExtensionality.fsti(179,81-179,96)
       (Valid
        ;; def=FStar.FunctionalExtensionality.fsti(165,64-165,83); use=FStar.FunctionalExtensionality.fsti(179,81-179,96)
        (FStar.FunctionalExtensionality.is_restricted_g
         uu___45
         uu___46
         @x0
         @x1
         (FStar.FunctionalExtensionality.on_domain_g uu___45 uu___46 @x0 @x1 @x2)))))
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

; QUERY ID: (FStar.FunctionalExtensionality.on_dom_g, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___309 () Universe)
; universe local constant
(declare-fun uu___310 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (f: (x: a -> Prims.GTot (b x)))
;   (g: (x: a -> Prims.GTot (b x)))
;   (sq_feq: Prims.squash (FStar.FunctionalExtensionality.feq_g f g)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain_g a f ==
;         FStar.FunctionalExtensionality.on_domain_g a g ==>
;         p pure_result) ==>
;     (forall (return_val: Type).
;         return_val == (x: a -> Prims.GTot (b x)) ==>
;         (forall (any_result: Prims.prop).
;             FStar.FunctionalExtensionality.on_domain_g a f ==
;             FStar.FunctionalExtensionality.on_domain_g a g ==
;             any_result ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.FunctionalExtensionality.on_domain_g a f ==
;                 FStar.FunctionalExtensionality.on_domain_g a g ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extensionality_1_g’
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
       (HasType @x0 (Tm_type uu___309))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___310 uu___309))
       (HasType @x2 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___309 uu___310))
       (HasType @x3 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___309 uu___310))
       (HasType
        @x4
        (Prims.squash (FStar.FunctionalExtensionality.feq_g uu___309 uu___310 @x0 @x1 @x2 @x3))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fst(90,19-90,53); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fst(90,19-90,53); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
               (=
                (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x2)
                (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_type (U_max uu___309 uu___310)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
             (= @x6 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___309 uu___310)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.prop)
                ;; def=FStar.Tactics.Effect.fsti(165,22-165,23); use=FStar.FunctionalExtensionality.fst(91,4-94,26)
                (=
                 (Prims.eq2
                  (U_max uu___309 uu___310)
                  (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___309 uu___310)
                  (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x2)
                  (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x3))
                 @x7))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(91,4-91,10)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.unit)
                   ;; def=FStar.FunctionalExtensionality.fst(91,11-91,47); use=FStar.FunctionalExtensionality.fst(91,4-91,10)
                   (=
                    (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x2)
                    (FStar.FunctionalExtensionality.on_domain_g uu___309 uu___310 @x0 @x1 @x3)))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-91,10)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(91,4-91,10)
                   (ApplyTT @x5 @x8)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalExtensionality.extensionality_1_g, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___133 () Universe)
; universe local constant
(declare-fun uu___134 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(98,7-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
  :named refinement_kinding_Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(98,7-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
       (and
        ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
        (Valid
         ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
         (FStar.FunctionalExtensionality.feq_g @u2 @u3 @x4 @x5 @x6 @x7))
        ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.unit)
            ;; def=FStar.FunctionalExtensionality.fst(99,22-99,56); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
            (=
             (FStar.FunctionalExtensionality.on_domain_g @u2 @u3 @x4 @x5 @x6)
             (FStar.FunctionalExtensionality.on_domain_g @u2 @u3 @x4 @x5 @x7)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
            (= @x8 @x1)))
          :qid refinement_interpretation_Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
  :named refinement_interpretation_Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
; haseq for Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(98,7-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
  :named haseqTm_refine_b5891d8a9b0bf9fd9212cfba8770b950))
; f: (x: a -> Prims.GTot (b x)) -> g: (x: a -> Prims.GTot (b x))   -> Lemma (requires feq_g f g) (ensures on_domain_g a f == on_domain_g a g) [SMTPat (feq_g f g)]
(declare-fun Tm_arrow_167c285b9d0793895aac036609be1c9d (Universe Universe Term Term) Term)
; kinding_Tm_arrow_167c285b9d0793895aac036609be1c9d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(96,21-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_167c285b9d0793895aac036609be1c9d @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_167c285b9d0793895aac036609be1c9d @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_167c285b9d0793895aac036609be1c9d))
  :named kinding_Tm_arrow_167c285b9d0793895aac036609be1c9d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(96,21-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_167c285b9d0793895aac036609be1c9d @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_167c285b9d0793895aac036609be1c9d @u2 @u3 @x4 @x5)))
    :qid FStar.FunctionalExtensionality_pre_typing_Tm_arrow_167c285b9d0793895aac036609be1c9d))
  :named FStar.FunctionalExtensionality_pre_typing_Tm_arrow_167c285b9d0793895aac036609be1c9d))
; interpretation_Tm_arrow_167c285b9d0793895aac036609be1c9d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fst(96,21-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_167c285b9d0793895aac036609be1c9d @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.FunctionalExtensionality.fst(96,21-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
          (Valid
           ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
           (FStar.FunctionalExtensionality.feq_g @u1 @u2 @x3 @x4 @x5 @x6))
          (HasType @x5 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x3 @x4 @u1 @u2))
          (HasType @x6 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x3 @x4 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_b5891d8a9b0bf9fd9212cfba8770b950 @u1 @u2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_167c285b9d0793895aac036609be1c9d.1))
      (IsTotFun @x0)
      ;; def=FStar.FunctionalExtensionality.fst(96,21-100,39); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x3 @x4 @u1 @u2))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_167c285b9d0793895aac036609be1c9d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_167c285b9d0793895aac036609be1c9d @u1 @u2 @x3 @x4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_167c285b9d0793895aac036609be1c9d))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_167c285b9d0793895aac036609be1c9d))


; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (f: (x: a -> Prims.GTot (b x)))
;   (g: (x: a -> Prims.GTot (b x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.FunctionalExtensionality.feq_g f g <==>
;           FStar.FunctionalExtensionality.on_domain_g a f ==
;           FStar.FunctionalExtensionality.on_domain_g a g) ==>
;         p pure_result) ==>
;     (forall (f: (x: a -> Prims.GTot (b x))) (g: (x: a -> Prims.GTot (b x))).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           FStar.FunctionalExtensionality.feq_g f g /\
;           (forall (pure_result: Prims.unit).
;               FStar.FunctionalExtensionality.on_domain_g a f ==
;               FStar.FunctionalExtensionality.on_domain_g a g ==>
;               p pure_result) ==>
;           FStar.FunctionalExtensionality.feq_g f g /\
;           (forall (any_result: Prims.unit) (pure_result: Prims.unit).
;               FStar.FunctionalExtensionality.on_domain_g a f ==
;               FStar.FunctionalExtensionality.on_domain_g a g ==>
;               p pure_result)) /\
;     (forall (any_result:
;         (f: (x: a -> Prims.GTot (b x)) -> g: (x: a -> Prims.GTot (b x))
;             -> FStar.Pervasives.Lemma (requires FStar.FunctionalExtensionality.feq_g f g)
;                 (ensures
;                   FStar.FunctionalExtensionality.on_domain_g a f ==
;                   FStar.FunctionalExtensionality.on_domain_g a g)
;                 [SMTPat (FStar.FunctionalExtensionality.feq_g f g)])).
;         (forall (f: (x: a -> Prims.GTot (b x))) (g: (x: a -> Prims.GTot (b x))).
;             {:pattern FStar.FunctionalExtensionality.feq_g f g}
;             FStar.FunctionalExtensionality.feq_g f g ==>
;             FStar.FunctionalExtensionality.on_domain_g a f ==
;             FStar.FunctionalExtensionality.on_domain_g a g) ==>
;         (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extensionality_g’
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
       (HasType @x0 (Tm_type uu___133))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___134 uu___133))
       (HasType @x2 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134))
       (HasType @x3 (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.FunctionalExtensionality.fsti(189,21-189,78); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
              (or
               label_2
               ;; def=FStar.FunctionalExtensionality.fsti(189,21-189,78); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
               (iff
                ;; def=FStar.FunctionalExtensionality.fsti(189,22-189,37); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
                (Valid
                 ;; def=FStar.FunctionalExtensionality.fsti(189,22-189,37); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
                 (FStar.FunctionalExtensionality.feq_g uu___133 uu___134 @x0 @x1 @x2 @x3))
                ;; def=FStar.FunctionalExtensionality.fsti(189,43-189,77); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
                (=
                 (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x2)
                 (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
         (and
          ;; def=FStar.FunctionalExtensionality.fst(97,3-103,6); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
          (forall ((@x5 Term) (@x6 Term))
           (! (implies
             (and
              (HasType
               @x5
               (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134))
              (HasType
               @x6
               (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134)))
             ;; def=Prims.fst(373,4-373,44); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                 (Valid
                  ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                  (FStar.FunctionalExtensionality.feq_g uu___133 uu___134 @x0 @x1 @x5 @x6))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x8 Prims.unit))
                     ;; def=FStar.FunctionalExtensionality.fst(99,22-99,56); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                     (or
                      label_4
                      ;; def=FStar.FunctionalExtensionality.fst(99,22-99,56); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                      (=
                       (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x5)
                       (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x6))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                     (ApplyTT @x7 @x8)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                      (ApplyTT @x7 @x8)))
                   :qid @query.5)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                (and
                 ;; def=FStar.FunctionalExtensionality.fst(89,40-89,51); use=FStar.FunctionalExtensionality.fst(101,34-101,36)
                 (or
                  label_5
                  ;; def=FStar.FunctionalExtensionality.fst(89,40-89,51); use=FStar.FunctionalExtensionality.fst(101,34-101,36)
                  (Valid
                   ;; def=FStar.FunctionalExtensionality.fst(89,40-89,51); use=FStar.FunctionalExtensionality.fst(101,34-101,36)
                   (FStar.FunctionalExtensionality.feq_g uu___133 uu___134 @x0 @x1 @x5 @x6)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(101,7-101,36)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 Prims.unit)
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalExtensionality.fst(101,7-101,25)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.FunctionalExtensionality.fst(90,19-90,53); use=FStar.FunctionalExtensionality.fst(101,7-101,25)
                        (=
                         (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x5)
                         (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x6)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,25)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalExtensionality.fst(101,7-101,25)
                        (ApplyTT @x7 @x9)))
                      :qid @query.7)))
                   :qid @query.6))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_arrow_167c285b9d0793895aac036609be1c9d uu___133 uu___134 @x0 @x1))
              ;; def=FStar.FunctionalExtensionality.fst(97,3-103,6); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134))
                  (HasType
                   @x7
                   (Tm_ghost_arrow_f65087da46b8e84d7da0f5f0d93d5e44 @x0 @x1 uu___133 uu___134))
                  ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(98,23-98,38)
                  (Valid
                   ;; def=FStar.FunctionalExtensionality.fst(98,23-98,38); use=FStar.FunctionalExtensionality.fst(98,23-98,38)
                   (FStar.FunctionalExtensionality.feq_g uu___133 uu___134 @x0 @x1 @x6 @x7)))
                 ;; def=FStar.FunctionalExtensionality.fst(99,22-99,56); use=FStar.FunctionalExtensionality.fst(99,22-99,56)
                 (=
                  (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x6)
                  (FStar.FunctionalExtensionality.on_domain_g uu___133 uu___134 @x0 @x1 @x7)))
                :pattern ((FStar.FunctionalExtensionality.feq_g uu___133 uu___134 @x0 @x1 @x6 @x7))
                :qid @query.9)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalExtensionality.fst(97,3-103,6)
                 (ApplyTT @x4 @x6)))
               :qid @query.10)))
            :qid @query.8))))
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

; QUERY ID: (FStar.FunctionalExtensionality.extensionality_g, 1)
; STATUS: unsat
