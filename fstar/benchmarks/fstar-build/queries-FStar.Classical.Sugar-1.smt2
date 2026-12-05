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

(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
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
(declare-fun uu___48 () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b46e74b04b958b2e2220a0876a9d032a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fst(29,4-29,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fst(29,4-29,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fst(29,4-29,15)
      (exists ((@x5 Term))
       (! (and
         (HasType @x5 @x3)
         ;; def=FStar.Classical.Sugar.fsti(66,36-66,39); use=FStar.Classical.Sugar.fst(29,4-29,15)
         (Valid
          ;; def=FStar.Classical.Sugar.fsti(66,36-66,39); use=FStar.Classical.Sugar.fst(29,4-29,15)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
; haseq for Tm_refine_b46e74b04b958b2e2220a0876a9d032a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Classical.Sugar.fst(29,4-29,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2))))
    :qid haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
; x: t -> _: squash (p x) -> squash q
(declare-fun Tm_arrow_86217eb94f68733aa08e3117be62d10a (Term Term Term Universe) Term)
; kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Classical.Sugar.fst(29,4-29,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named kinding_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Classical.Sugar.fst(29,4-29,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x2 @x3 @x4 @u5)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
; interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Classical.Sugar.fst(29,4-29,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Classical.Sugar.fst(29,4-29,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT @x2 @x5))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (Prims.squash @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Classical.Sugar.fst(29,4-29,18)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x1 @x2 @x3 @u4)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_86217eb94f68733aa08e3117be62d10a))


; Encoding query formula : forall (t: Type)
;   (p: (_: t -> Prims.prop))
;   (q: Prims.prop)
;   (s_ex_p: Prims.squash (exists (x: t). p x))
;   (f: (x: t -> _: Prims.squash (p x) -> Prims.squash q)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (exists (x: t). p x)) (x: t{p x}).
;     (* - Could not prove post-condition *) p x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_elim’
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
       (HasType @x0 (Tm_type uu___48))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___48))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___48 @x0 @x1))
       (HasType @x4 (Tm_arrow_86217eb94f68733aa08e3117be62d10a @x0 @x1 @x2 uu___48)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(30,2-30,48)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___48 @x0 @x1))
         ;; def=FStar.Classical.Sugar.fst(30,2-30,48); use=FStar.Classical.Sugar.fst(30,2-30,48)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___48 @x1 @x0))
            ;; def=FStar.Classical.Sugar.fsti(67,24-67,29); use=FStar.Classical.Sugar.fst(30,46-30,48)
            (or
             label_1
             ;; def=FStar.Classical.Sugar.fsti(67,24-67,29); use=FStar.Classical.Sugar.fst(30,46-30,48)
             (Valid
              ;; def=FStar.Classical.Sugar.fsti(67,24-67,29); use=FStar.Classical.Sugar.fst(30,46-30,48)
              (ApplyTT @x1 @x6))))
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

; QUERY ID: (FStar.Classical.Sugar.exists_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_913239c2cf9dc8a14e1f047e0206138d (Term Term) Term)
; haseq for Tm_refine_913239c2cf9dc8a14e1f047e0206138d
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))))
    :qid haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
      (implies
       ;; def=FStar.Classical.fsti(29,20-29,21); use=FStar.Classical.fsti(29,35-29,36)
       (Valid
        ;; def=FStar.Classical.fsti(29,20-29,21); use=FStar.Classical.fsti(29,35-29,36)
        @x2)
       ;; def=FStar.Classical.fsti(29,23-29,24); use=FStar.Classical.fsti(29,41-29,42)
       (Valid
        ;; def=FStar.Classical.fsti(29,23-29,24); use=FStar.Classical.fsti(29,41-29,42)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fsti(29,34-29,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
(push) ;; push{1
(declare-fun label_1 () Bool)

; _: unit -> squash p
(declare-fun Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 (Term) Term)
; kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
  :named kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
; interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.unit) (HasType (ApplyTT @x0 @x2) (Prims.squash @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (_: Prims.squash (p ==> q))
;   (f: (_: Prims.unit -> Prims.squash p)).
;   (* - Could not prove post-condition *) forall (b: Prims.squash p). p ==> q
; Context: While encoding a query
; While typechecking the top-level declaration ‘let implies_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))
       (HasType @x3 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fsti(78,4-78,7)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.squash @x0))
          ;; def=FStar.Classical.Sugar.fsti(73,9-73,10); use=FStar.Classical.Sugar.fsti(76,31-76,32)
          (Valid
           ;; def=FStar.Classical.Sugar.fsti(73,9-73,10); use=FStar.Classical.Sugar.fsti(76,31-76,32)
           @x0))
         ;; def=FStar.Classical.Sugar.fsti(74,9-74,10); use=FStar.Classical.Sugar.fsti(78,4-78,7)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(74,9-74,10); use=FStar.Classical.Sugar.fsti(77,11-77,12)
          (Valid
           ;; def=FStar.Classical.Sugar.fsti(74,9-74,10); use=FStar.Classical.Sugar.fsti(77,11-77,12)
           @x1)))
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

; QUERY ID: (FStar.Classical.Sugar.implies_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: Prims.squash a -> Prims.squash b
(declare-fun Tm_arrow_52a443f9c5c3ac711219b878d562ee7a (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x3) (Prims.squash @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
  :named FStar.Classical_interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fsti(29,48-29,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
  :named kinding_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a))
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
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(36,18-36,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(36,18-36,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(36,18-36,26)
      (or
       ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(36,19-36,20)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(36,19-36,20)
        @x2)
       ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(36,24-36,25)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(36,24-36,25)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; haseq for Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(36,18-36,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))))
    :qid haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))


(declare-fun Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.Sugar.fst(40,4-40,73)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.Sugar.fst(40,4-40,73)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
           (Valid
            ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
            @x2))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.Sugar.fst(40,4-40,73)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.Sugar.fst(40,4-40,73)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2)))
    :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; haseq for Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0))))
    :qid haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; _: squash p -> Lemma (ensures r)
(declare-fun Tm_arrow_5a09d816ec17554127b9c87c7b2c083f (Term Term) Term)
; kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x2 @x3)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
; interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.Sugar.fst(40,4-40,73)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x1 @x2)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))


; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (r: Prims.prop)
;   (x: Prims.squash (p \/ q))
;   (f: (_: Prims.squash p -> Prims.squash r))
;   (g: (_: Prims.squash q -> Prims.squash r)).
;   (* - Could not prove post-condition *)
;   (forall (_: Prims.squash p).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         (forall (pure_result: Prims.unit). r ==> p pure_result) ==>
;         p /\
;         (forall (any_result: Prims.unit) (any_result: Prims.squash r) (any_result: Prims.squash r).
;             p any_result)) /\
;   (forall (any_result: (_: Prims.squash p -> FStar.Pervasives.Lemma (ensures r))).
;       (forall (_: Prims.squash q).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit). r ==> p pure_result) ==>
;             q /\
;             (forall (any_result: Prims.unit)
;                 (any_result: Prims.squash r)
;                 (any_result: Prims.squash r).
;                 p any_result)) /\
;       (forall (any_result: (_: Prims.squash q -> FStar.Pervasives.Lemma (ensures r)))
;           (pure_result: Prims.unit).
;           (p \/ q ==> r) ==> r))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_elim_simple’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))
       (HasType @x4 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x2))
       (HasType @x5 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(40,4-40,73)
      (and
       ;; def=FStar.Classical.Sugar.fst(40,4-40,73); use=FStar.Classical.Sugar.fst(40,4-40,73)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 (Prims.squash @x0))
          ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.Sugar.fst(40,4-40,73)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.Sugar.fst(40,52-40,56)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (or label_1 (HasType @x8 Prims.unit))
                  ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                  (or
                   label_2
                   ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                   (Valid
                    ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                    @x2)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,52-40,56)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,52-40,56)
                  (ApplyTT @x7 @x8)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,52-40,56)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,52-40,56)
                   (ApplyTT @x7 @x8)))
                :qid @query.3)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(40,52-40,56)
             (and
              ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(40,54-40,56)
              (or
               label_3
               ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(37,18-37,19)
               (Valid
                ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(37,18-37,19)
                @x0))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,52-40,56)
              (forall ((@x8 Term))
               (! (implies
                 (HasType @x8 Prims.unit)
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,52-40,56)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 (Prims.squash @x2))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,52-40,56)
                    (forall ((@x10 Term))
                     (! (implies
                       (HasType @x10 (Prims.squash @x2))
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(40,52-40,56)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(40,52-40,56)
                        (ApplyTT @x7 @x10)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,4-40,73)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(40,4-40,73)
          (and
           ;; def=FStar.Classical.Sugar.fst(40,4-40,73); use=FStar.Classical.Sugar.fst(40,4-40,73)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (Prims.squash @x1))
              ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.Sugar.fst(40,4-40,73)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.Sugar.fst(40,68-40,72)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (or label_4 (HasType @x9 Prims.unit))
                      ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                      (or
                       label_5
                       ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                       (Valid
                        ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                        @x2)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,68-40,72)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,68-40,72)
                      (ApplyTT @x8 @x9)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,68-40,72)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(40,68-40,72)
                       (ApplyTT @x8 @x9)))
                    :qid @query.10)))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(40,68-40,72)
                 (and
                  ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(40,70-40,72)
                  (or
                   label_6
                   ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(38,18-38,19)
                   (Valid
                    ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(38,18-38,19)
                    @x1))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,68-40,72)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 Prims.unit)
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,68-40,72)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 (Prims.squash @x2))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,68-40,72)
                        (forall ((@x11 Term))
                         (! (implies
                           (HasType @x11 (Prims.squash @x2))
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(40,68-40,72)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(40,68-40,72)
                            (ApplyTT @x8 @x11)))
                          :qid @query.13)))
                       :qid @query.12)))
                    :qid @query.11))))
                :qid @query.9)))
             :qid @query.8))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(40,4-40,73)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x1 @x2))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.Sugar.fst(40,14-40,21)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.unit)
                  ;; def=FStar.Classical.fsti(358,12-358,34); use=FStar.Classical.Sugar.fst(40,14-40,21)
                  (implies
                   ;; def=FStar.Classical.fsti(358,13-358,21); use=FStar.Classical.Sugar.fst(40,14-40,21)
                   (or
                    ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(40,23-40,24)
                    (Valid
                     ;; def=FStar.Classical.Sugar.fst(33,9-33,10); use=FStar.Classical.Sugar.fst(40,23-40,24)
                     @x0)
                    ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(40,26-40,27)
                    (Valid
                     ;; def=FStar.Classical.Sugar.fst(34,9-34,10); use=FStar.Classical.Sugar.fst(40,26-40,27)
                     @x1))
                   ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                   (Valid
                    ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,39-40,40)
                    @x2)))
                 ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(40,4-40,73)
                 (or
                  label_7
                  ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(39,16-39,17)
                  (Valid
                   ;; def=FStar.Classical.Sugar.fst(35,9-35,10); use=FStar.Classical.Sugar.fst(39,16-39,17)
                   @x2)))
                :qid @query.15)))
             :qid @query.14))))
         :qid @query.7))))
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

; QUERY ID: (FStar.Classical.Sugar.or_elim_simple, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_953a6e4e702e848a7213bd619baaa22d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(86,18-86,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(86,18-86,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(86,18-86,22)
      (not
       ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
       (Valid
        ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2)))
    :qid refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; haseq for Tm_refine_953a6e4e702e848a7213bd619baaa22d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(86,18-86,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))))
    :qid haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
; _: squash (~p) -> prop
(declare-fun Tm_arrow_71288ab8647c964142b2f2e55b7e671d (Term) Term)
; kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fsti(86,11-86,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fsti(86,11-86,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fsti(86,11-86,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fsti(86,11-86,30)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
(declare-fun Tm_refine_044452ce08fa2077b813992baef379a7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(88,21-88,31); use=FStar.Classical.Sugar.fsti(88,21-88,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(88,21-88,31); use=FStar.Classical.Sugar.fsti(88,21-88,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(88,21-88,31); use=FStar.Classical.Sugar.fsti(88,21-88,31)
      (or
       ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(88,22-88,23)
       (Valid
        ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(88,22-88,23)
        @x2)
       ;; def=FStar.Classical.Sugar.fsti(88,27-88,30); use=FStar.Classical.Sugar.fsti(88,27-88,30)
       (Valid
        ;; def=FStar.Classical.Sugar.fsti(88,27-88,30); use=FStar.Classical.Sugar.fsti(88,27-88,30)
        (ApplyTT @x3 Tm_unit)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
; haseq for Tm_refine_044452ce08fa2077b813992baef379a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(88,21-88,31); use=FStar.Classical.Sugar.fsti(88,21-88,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))))
    :qid haseqTm_refine_044452ce08fa2077b813992baef379a7))
  :named haseqTm_refine_044452ce08fa2077b813992baef379a7))


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash (~p) -> Prims.prop))
;   (r: Prims.prop)
;   (p_or: Prims.squash (p \/ q ()))
;   (left: (_: Prims.squash p -> Prims.squash r)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash (~p)).
;     (* - Subtyping check failed\n  - Expected type Prims.squash (~p) got type Prims.unit *) ~p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.Sugar.or_elim’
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
   ;; def=FStar.Classical.Sugar.fsti(84,0-91,18); use=FStar.Classical.Sugar.fsti(84,0-91,18)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))
       (HasType @x4 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x2)))
      ;; def=FStar.Classical.Sugar.fsti(85,11-91,18); use=FStar.Classical.Sugar.fsti(85,11-91,18)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
         ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(90,39-90,41)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fsti(90,39-90,41)
          (not
           ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
           (Valid
            ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
            @x0))))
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

; QUERY ID: (FStar.Classical.Sugar.or_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_953a6e4e702e848a7213bd619baaa22d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
      (not
       ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2)))
    :qid refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; haseq for Tm_refine_953a6e4e702e848a7213bd619baaa22d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))))
    :qid haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
; _: squash (~p) -> prop
(declare-fun Tm_arrow_71288ab8647c964142b2f2e55b7e671d (Term) Term)
; kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1))
     (and
      ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
(declare-fun Tm_refine_044452ce08fa2077b813992baef379a7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
      (or
       ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(46,22-46,23)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(46,22-46,23)
        @x2)
       ;; def=FStar.Classical.Sugar.fst(46,27-46,30); use=FStar.Classical.Sugar.fst(46,27-46,30)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(46,27-46,30); use=FStar.Classical.Sugar.fst(46,27-46,30)
        (ApplyTT @x3 Tm_unit)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
; haseq for Tm_refine_044452ce08fa2077b813992baef379a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))))
    :qid haseqTm_refine_044452ce08fa2077b813992baef379a7))
  :named haseqTm_refine_044452ce08fa2077b813992baef379a7))


; _: squash (~p) -> _: squash (q ()) -> squash r
(declare-fun Tm_arrow_c178bab609c8a748ce7b9631b85595c3 (Term Term Term) Term)
; kinding_Tm_arrow_c178bab609c8a748ce7b9631b85595c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(48,15-48,60); use=FStar.Classical.Sugar.fst(48,15-48,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))
  :named kinding_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(48,15-48,60); use=FStar.Classical.Sugar.fst(48,15-48,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x2 @x3 @x4)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))
; interpretation_Tm_arrow_c178bab609c8a748ce7b9631b85595c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(48,15-48,60); use=FStar.Classical.Sugar.fst(48,15-48,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fst(48,15-48,60); use=FStar.Classical.Sugar.fst(48,15-48,60)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
          (HasType @x5 (Prims.squash (ApplyTT @x2 Tm_unit))))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (Prims.squash @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_c178bab609c8a748ce7b9631b85595c3.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fst(48,15-48,60); use=FStar.Classical.Sugar.fst(48,15-48,60)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_c178bab609c8a748ce7b9631b85595c3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x1 @x2 @x3)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_c178bab609c8a748ce7b9631b85595c3))


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash (~p) -> Prims.prop))
;   (r: Prims.prop)
;   (p_or: Prims.squash (p \/ q ()))
;   (left: (_: Prims.squash p -> Prims.squash r))
;   (right: (_: Prims.squash (~p) -> _: Prims.squash (q ()) -> Prims.squash r)).
;   (* - Could not prove post-condition *)
;   (p \/ ~p) /\
;   (forall (any_result: Prims.unit) (np: Prims.squash (~p)).
;       (* - Could not prove post-condition *)
;       ~p /\
;       (forall (any_result: Prims.unit) (any_result: Prims.prop).
;           q () == any_result ==> (forall (b: Prims.squash (p \/ q ())). ~p)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))
       (HasType @x4 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x2))
       (HasType @x5 (Tm_arrow_c178bab609c8a748ce7b9631b85595c3 @x0 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(50,4-55,59)
      (and
       ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(50,28-50,30)
       (or
        label_1
        ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(50,19-50,20)
        (Valid
         ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(50,19-50,20)
         @x0)
        ;; def=FStar.Classical.Sugar.fst(50,21-50,25); use=FStar.Classical.Sugar.fst(50,28-50,30)
        (not
         ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(50,23-50,24)
         (Valid
          ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(50,23-50,24)
          @x0)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(50,4-55,59)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Prims.unit)
          ;; def=FStar.Classical.Sugar.fst(50,4-55,59); use=FStar.Classical.Sugar.fst(50,4-55,59)
          (forall ((@x7 Term))
           (! (implies
             (HasType @x7 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(53,14-55,58)
             (and
              ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(53,34-53,36)
              (or
               label_2
               ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(53,34-53,36)
               (not
                ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
                (Valid
                 ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
                 @x0)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(53,14-55,58)
              (forall ((@x8 Term))
               (! (implies
                 (HasType @x8 Prims.unit)
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(53,14-55,58)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 Prims.prop)
                     ;; def=FStar.Classical.Sugar.fst(34,9-53,37); use=FStar.Classical.Sugar.fst(53,14-55,58)
                     (= (ApplyTT @x1 Tm_unit) @x9))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(53,14-55,58)
                    (forall ((@x10 Term))
                     (! (implies
                       (HasType @x10 (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))
                       ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(55,36-55,38)
                       (or
                        label_3
                        ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(55,44-55,57)
                        (not
                         ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
                         (Valid
                          ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
                          @x0))))
                      :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.Sugar.or_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_953a6e4e702e848a7213bd619baaa22d (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
      (not
       ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2)))
    :qid refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; haseq for Tm_refine_953a6e4e702e848a7213bd619baaa22d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(44,18-44,22)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))))
    :qid haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
; _: squash (~p) -> prop
(declare-fun Tm_arrow_71288ab8647c964142b2f2e55b7e671d (Term) Term)
; kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1))
     (and
      ;; def=FStar.Classical.Sugar.fst(44,11-44,30); use=FStar.Classical.Sugar.fst(44,11-44,30)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
(declare-fun Tm_refine_044452ce08fa2077b813992baef379a7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_kinding_Tm_refine_044452ce08fa2077b813992baef379a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
      (or
       ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(46,22-46,23)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(46,22-46,23)
        @x2)
       ;; def=FStar.Classical.Sugar.fst(46,27-46,30); use=FStar.Classical.Sugar.fst(46,27-46,30)
       (Valid
        ;; def=FStar.Classical.Sugar.fst(46,27-46,30); use=FStar.Classical.Sugar.fst(46,27-46,30)
        (ApplyTT @x3 Tm_unit)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_044452ce08fa2077b813992baef379a7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
  :named refinement_interpretation_Tm_refine_044452ce08fa2077b813992baef379a7))
; haseq for Tm_refine_044452ce08fa2077b813992baef379a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(46,21-46,31); use=FStar.Classical.Sugar.fst(46,21-46,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))))
    :qid haseqTm_refine_044452ce08fa2077b813992baef379a7))
  :named haseqTm_refine_044452ce08fa2077b813992baef379a7))


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash (~p) -> Prims.prop))
;   (r: Prims.prop)
;   (p_or: Prims.squash (p \/ q ()))
;   (left: (_: Prims.squash p -> Prims.squash r)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash (~p)).
;     (* - Subtyping check failed\n  - Expected type Prims.squash (~p) got type Prims.unit *) ~p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let or_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_044452ce08fa2077b813992baef379a7 @x0 @x1))
       (HasType @x4 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x2)))
      ;; def=FStar.Classical.Sugar.fst(50,4-55,59); use=FStar.Classical.Sugar.fst(50,4-55,59)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
         ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(48,39-48,41)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(44,18-44,22); use=FStar.Classical.Sugar.fst(50,4-55,59)
          (not
           ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
           (Valid
            ;; def=FStar.Classical.Sugar.fst(43,9-43,10); use=FStar.Classical.Sugar.fst(44,20-44,21)
            @x0))))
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

; QUERY ID: (FStar.Classical.Sugar.or_elim, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; _: squash p -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fsti(98,11-98,27)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fsti(98,11-98,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fsti(98,11-98,27)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fsti(98,11-98,27)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_0e6764ea7cf9747bf338120e46774802 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(100,18-100,28); use=FStar.Classical.Sugar.fsti(100,18-100,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(100,18-100,28); use=FStar.Classical.Sugar.fsti(100,18-100,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(97,9-97,10); use=FStar.Classical.Sugar.fsti(100,19-100,20)
      (Valid
       ;; def=FStar.Classical.Sugar.fsti(97,9-97,10); use=FStar.Classical.Sugar.fsti(100,19-100,20)
       @x2)
      ;; def=FStar.Classical.Sugar.fsti(100,24-100,27); use=FStar.Classical.Sugar.fsti(100,24-100,27)
      (Valid
       ;; def=FStar.Classical.Sugar.fsti(100,24-100,27); use=FStar.Classical.Sugar.fsti(100,24-100,27)
       (ApplyTT @x3 Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; haseq for Tm_refine_0e6764ea7cf9747bf338120e46774802
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(100,18-100,28); use=FStar.Classical.Sugar.fsti(100,18-100,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1))))
    :qid haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
  :named haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (r: Prims.prop)
;   (_: Prims.squash (p /\ q ())).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.Sugar.and_elim’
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
   ;; def=FStar.Classical.Sugar.fsti(96,0-102,18); use=FStar.Classical.Sugar.fsti(96,0-102,18)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1)))
      ;; def=FStar.Classical.Sugar.fsti(97,11-102,18); use=FStar.Classical.Sugar.fsti(97,11-102,18)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fsti(97,9-97,10); use=FStar.Classical.Sugar.fsti(101,32-101,34)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(97,9-97,10); use=FStar.Classical.Sugar.fsti(98,18-98,19)
          (Valid
           ;; def=FStar.Classical.Sugar.fsti(97,9-97,10); use=FStar.Classical.Sugar.fsti(98,18-98,19)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.and_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: squash p -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_0e6764ea7cf9747bf338120e46774802 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(60,24-60,25)
      (Valid
       ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(60,24-60,25)
       @x2)
      ;; def=FStar.Classical.Sugar.fst(60,29-60,32); use=FStar.Classical.Sugar.fst(60,29-60,32)
      (Valid
       ;; def=FStar.Classical.Sugar.fst(60,29-60,32); use=FStar.Classical.Sugar.fst(60,29-60,32)
       (ApplyTT @x3 Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; haseq for Tm_refine_0e6764ea7cf9747bf338120e46774802
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1))))
    :qid haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
  :named haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
; _: squash p -> _: squash (q ()) -> squash r
(declare-fun Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 (Term Term Term) Term)
; kinding_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(61,16-61,58); use=FStar.Classical.Sugar.fst(61,16-61,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
  :named kinding_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(61,16-61,58); use=FStar.Classical.Sugar.fst(61,16-61,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x2 @x3 @x4)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
; interpretation_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(61,16-61,58); use=FStar.Classical.Sugar.fst(61,16-61,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.Sugar.fst(61,16-61,58); use=FStar.Classical.Sugar.fst(61,16-61,58)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Prims.squash @x1)) (HasType @x5 (Prims.squash (ApplyTT @x2 Tm_unit))))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (Prims.squash @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fst(61,16-61,58); use=FStar.Classical.Sugar.fst(61,16-61,58)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Prims.squash @x1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x1 @x2 @x3)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122))
; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (r: Prims.prop)
;   (x: Prims.squash (p /\ q ()))
;   (f: (_: Prims.squash p -> _: Prims.squash (q ()) -> Prims.squash r)).
;   (* - Could not prove post-condition *) p /\ (forall (any_result: Prims.unit). q ())
; Context: While encoding a query
; While typechecking the top-level declaration ‘let and_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1))
       (HasType @x4 (Tm_arrow_8ca607462ff2b27ed083c9dd0b0a0122 @x0 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(63,4-63,11)
      (and
       ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(63,6-63,8)
       (or
        label_1
        ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(61,23-61,24)
        (Valid
         ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(61,23-61,24)
         @x0))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(63,4-63,11)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Prims.unit)
          ;; def=FStar.Classical.Sugar.fst(61,35-61,40); use=FStar.Classical.Sugar.fst(63,9-63,11)
          (or
           label_2
           ;; def=FStar.Classical.Sugar.fst(61,35-61,40); use=FStar.Classical.Sugar.fst(63,9-63,11)
           (Valid
            ;; def=FStar.Classical.Sugar.fst(61,35-61,40); use=FStar.Classical.Sugar.fst(63,9-63,11)
            (ApplyTT @x1 Tm_unit))))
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

; QUERY ID: (FStar.Classical.Sugar.and_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; _: squash p -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fst(58,16-58,32); use=FStar.Classical.Sugar.fst(58,16-58,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_0e6764ea7cf9747bf338120e46774802 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_kinding_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(60,24-60,25)
      (Valid
       ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(60,24-60,25)
       @x2)
      ;; def=FStar.Classical.Sugar.fst(60,29-60,32); use=FStar.Classical.Sugar.fst(60,29-60,32)
      (Valid
       ;; def=FStar.Classical.Sugar.fst(60,29-60,32); use=FStar.Classical.Sugar.fst(60,29-60,32)
       (ApplyTT @x3 Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
  :named refinement_interpretation_Tm_refine_0e6764ea7cf9747bf338120e46774802))
; haseq for Tm_refine_0e6764ea7cf9747bf338120e46774802
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(60,23-60,33); use=FStar.Classical.Sugar.fst(60,23-60,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1))))
    :qid haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
  :named haseqTm_refine_0e6764ea7cf9747bf338120e46774802))
; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (r: Prims.prop)
;   (x: Prims.squash (p /\ q ())).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let and_elim’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_refine_0e6764ea7cf9747bf338120e46774802 @x0 @x1)))
      ;; def=FStar.Classical.Sugar.fst(63,4-63,11); use=FStar.Classical.Sugar.fst(63,4-63,11)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(61,37-61,39)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(58,23-58,24)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(57,14-57,15); use=FStar.Classical.Sugar.fst(58,23-58,24)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.and_elim, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; x: a -> Prims.squash (p x)
(declare-fun Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 (Term Term Universe) Term)
; interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
; kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> Prims.squash (p x))).
;   (* - Could not prove post-condition *)
;   forall (x: a).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). p x ==> p pure_result) ==>
;       (forall (b: Prims.squash (p x)) (any_result: Prims.squash (p x)). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_intro’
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
       (HasType @x0 (Tm_type uu___34))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___34))
       (HasType @x2 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___34)))
      ;; def=FStar.Classical.Sugar.fst(70,3-71,32); use=FStar.Classical.Sugar.fst(70,3-71,32)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.Sugar.fst(70,3-71,32)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.Sugar.fst(70,33-70,36)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x5 Prims.unit))
                 ;; def=FStar.Classical.Sugar.fst(70,25-70,30); use=FStar.Classical.Sugar.fst(70,33-70,36)
                 (or
                  label_2
                  ;; def=FStar.Classical.Sugar.fst(70,25-70,30); use=FStar.Classical.Sugar.fst(70,33-70,36)
                  (Valid
                   ;; def=FStar.Classical.Sugar.fst(70,25-70,30); use=FStar.Classical.Sugar.fst(70,33-70,36)
                   (ApplyTT @x1 @x3))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(70,33-70,36)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(70,33-70,36)
                 (ApplyTT @x4 @x5)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(70,33-70,36)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(70,33-70,36)
                  (ApplyTT @x4 @x5)))
               :qid @query.3)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(70,33-70,36)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Prims.squash (ApplyTT @x1 @x3)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(70,33-70,36)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Prims.squash (ApplyTT @x1 @x3)))
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(70,33-70,36)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(70,33-70,36)
                   (ApplyTT @x4 @x6)))
                 :qid @query.5)))
              :qid @query.4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.Sugar.forall_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (v: a) (f: Prims.squash (p v)).
;   (* - Could not prove post-condition *) exists (x: a). p x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_intro_simple’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___36))
       (HasType @x2 @x0)
       (HasType @x3 (Prims.squash (ApplyTT @x1 @x2))))
      ;; def=FStar.Classical.Sugar.fst(78,16-78,31); use=FStar.Classical.Sugar.fst(79,4-79,6)
      (or
       label_1
       ;; def=FStar.Classical.Sugar.fst(78,16-78,31); use=FStar.Classical.Sugar.fst(79,4-79,6)
       (exists ((@x4 Term))
        (! (and
          (HasType @x4 @x0)
          ;; def=FStar.Classical.Sugar.fst(78,27-78,30); use=FStar.Classical.Sugar.fst(79,4-79,6)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(78,27-78,30); use=FStar.Classical.Sugar.fst(79,4-79,6)
           (ApplyTT @x1 @x4)))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.Sugar.exists_intro_simple, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: squash p -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: Name FStar.Classical.Sugar.and_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fst(57,4-57,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fst(57,4-57,12)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: Name FStar.Classical.Sugar.and_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(98,11-98,27); use=FStar.Classical.Sugar.fst(57,4-57,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash p -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.Sugar.implies_intro’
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
   ;; def=FStar.Classical.Sugar.fsti(122,0-126,28); use=FStar.Classical.Sugar.fsti(122,0-126,28)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0)))
      ;; def=FStar.Classical.Sugar.fsti(123,11-126,28); use=FStar.Classical.Sugar.fsti(123,11-126,28)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fsti(123,9-123,10); use=FStar.Classical.Sugar.fsti(125,38-125,40)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(123,9-123,10); use=FStar.Classical.Sugar.fsti(124,18-124,19)
          (Valid
           ;; def=FStar.Classical.Sugar.fsti(123,9-123,10); use=FStar.Classical.Sugar.fsti(124,18-124,19)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.implies_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: squash p -> squash (q ())
(declare-fun Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a (Term Term) Term)
; kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(93,12-93,42); use=FStar.Classical.Sugar.fst(93,12-93,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
  :named kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(93,12-93,42); use=FStar.Classical.Sugar.fst(93,12-93,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x2 @x3)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
; interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(93,12-93,42); use=FStar.Classical.Sugar.fst(93,12-93,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fst(93,12-93,42); use=FStar.Classical.Sugar.fst(93,12-93,42)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Prims.squash (ApplyTT @x2 Tm_unit))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x1 @x2)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (f: (_: Prims.squash p -> Prims.squash (q ()))).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash p).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). q () ==> p pure_result) ==>
;       p /\
;       (forall (any_result: Prims.unit)
;           (any_result: Prims.squash (q ()))
;           (any_result: Prims.squash (q ())).
;           p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let implies_intro’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1)))
      ;; def=FStar.Classical.Sugar.fst(95,4-95,48); use=FStar.Classical.Sugar.fst(95,4-95,48)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x0))
         ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.Sugar.fst(95,4-95,48)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.Sugar.fst(95,44-95,48)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x5 Prims.unit))
                 ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.Sugar.fst(95,44-95,48)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.Sugar.fst(95,44-95,48)
                  (Valid
                   ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.Sugar.fst(95,44-95,48)
                   (ApplyTT @x1 Tm_unit))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(95,44-95,48)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(95,44-95,48)
                 (ApplyTT @x4 @x5)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(95,44-95,48)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.Sugar.fst(95,44-95,48)
                  (ApplyTT @x4 @x5)))
               :qid @query.3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(95,44-95,48)
            (and
             ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(95,46-95,48)
             (or
              label_3
              ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(93,19-93,20)
              (Valid
               ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(93,19-93,20)
               @x0))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(95,44-95,48)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 Prims.unit)
                ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(95,44-95,48)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Prims.squash (ApplyTT @x1 Tm_unit)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(95,44-95,48)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 (Prims.squash (ApplyTT @x1 Tm_unit)))
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(95,44-95,48)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.Sugar.fst(95,44-95,48)
                       (ApplyTT @x4 @x7)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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

; QUERY ID: (FStar.Classical.Sugar.implies_intro, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash p -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let implies_intro’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0)))
      ;; def=FStar.Classical.Sugar.fst(95,4-95,48); use=FStar.Classical.Sugar.fst(95,4-95,48)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(93,38-93,40)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(92,18-92,19)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(91,9-91,10); use=FStar.Classical.Sugar.fst(92,18-92,19)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.implies_intro, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: squash (~p) -> prop
(declare-fun Tm_arrow_71288ab8647c964142b2f2e55b7e671d (Term) Term)
; _: unit -> squash p
(declare-fun Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 (Term) Term)
(declare-fun Tm_refine_953a6e4e702e848a7213bd619baaa22d (Term) Term)
; interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: Name FStar.Classical.Sugar.or_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fst(42,4-42,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fst(42,4-42,11)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84
;;; Fact-ids: Name FStar.Classical.Sugar.implies_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x1))
     (and
      ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.unit) (HasType (ApplyTT @x0 @x2) (Prims.squash @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x1)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
; haseq for Tm_refine_953a6e4e702e848a7213bd619baaa22d
;;; Fact-ids: Name FStar.Classical.Sugar.or_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))))
    :qid haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named haseqTm_refine_953a6e4e702e848a7213bd619baaa22d))
; kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d
;;; Fact-ids: Name FStar.Classical.Sugar.or_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,11-86,30); use=FStar.Classical.Sugar.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
  :named kinding_Tm_arrow_71288ab8647c964142b2f2e55b7e671d))
; kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84
;;; Fact-ids: Name FStar.Classical.Sugar.implies_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(76,11-76,33); use=FStar.Classical.Sugar.fsti(76,11-76,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
  :named kinding_Tm_arrow_e5bf96e6b202d44baf035cb07df2da84))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.Sugar.or_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fst(42,4-42,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fst(42,4-42,11)
      (not
       ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
       (Valid
        ;; def=FStar.Classical.Sugar.fsti(85,9-85,10); use=FStar.Classical.Sugar.fsti(86,20-86,21)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x2)))
    :qid refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_interpretation_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.Sugar.or_elim; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(86,18-86,22); use=FStar.Classical.Sugar.fst(42,4-42,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
  :named refinement_kinding_Tm_refine_953a6e4e702e848a7213bd619baaa22d))
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash (~p) -> Prims.prop))
;   (f: (_: Prims.unit -> Prims.squash p)).
;   (* - Could not prove post-condition *) forall (b: Prims.squash p). p ==> p \/ q ()
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_intro_left’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0))
       (HasType @x2 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(102,4-102,7)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.squash @x0))
          ;; def=FStar.Classical.Sugar.fst(98,9-98,10); use=FStar.Classical.Sugar.fst(100,31-100,32)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(98,9-98,10); use=FStar.Classical.Sugar.fst(100,31-100,32)
           @x0))
         ;; def=FStar.Classical.Sugar.fst(101,16-101,26); use=FStar.Classical.Sugar.fst(102,4-102,7)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(98,9-98,10); use=FStar.Classical.Sugar.fst(101,17-101,18)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(98,9-98,10); use=FStar.Classical.Sugar.fst(101,17-101,18)
           @x0)
          ;; def=FStar.Classical.Sugar.fst(101,22-101,25); use=FStar.Classical.Sugar.fst(102,4-102,7)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(101,22-101,25); use=FStar.Classical.Sugar.fst(102,4-102,7)
           (ApplyTT @x1 Tm_unit))))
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

; QUERY ID: (FStar.Classical.Sugar.or_intro_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash (~p) -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash (~p)).
;     (* - Subtyping check failed\n  - Expected type Prims.squash (~p) got type Prims.unit *) ~p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.Sugar.or_intro_right’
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
   ;; def=FStar.Classical.Sugar.fsti(142,0-146,27); use=FStar.Classical.Sugar.fsti(142,0-146,27)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0)))
      ;; def=FStar.Classical.Sugar.fsti(143,11-146,27); use=FStar.Classical.Sugar.fsti(143,11-146,27)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
         ;; def=FStar.Classical.Sugar.fsti(144,18-144,22); use=FStar.Classical.Sugar.fsti(145,40-145,42)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(144,18-144,22); use=FStar.Classical.Sugar.fsti(145,40-145,42)
          (not
           ;; def=FStar.Classical.Sugar.fsti(143,9-143,10); use=FStar.Classical.Sugar.fsti(144,20-144,21)
           (Valid
            ;; def=FStar.Classical.Sugar.fsti(143,9-143,10); use=FStar.Classical.Sugar.fsti(144,20-144,21)
            @x0))))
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

; QUERY ID: (FStar.Classical.Sugar.or_intro_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; _: squash (~p) -> squash (q ())
(declare-fun Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f (Term Term) Term)
; kinding_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(107,11-107,44); use=FStar.Classical.Sugar.fst(107,11-107,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))
  :named kinding_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(107,11-107,44); use=FStar.Classical.Sugar.fst(107,11-107,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x2 @x3)))
    :qid FStar.Classical.Sugar_pre_typing_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))
  :named FStar.Classical.Sugar_pre_typing_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))
; interpretation_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fst(107,11-107,44); use=FStar.Classical.Sugar.fst(107,11-107,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fst(107,11-107,44); use=FStar.Classical.Sugar.fst(107,11-107,44)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x1))
         (HasType (ApplyTT @x0 @x3) (Prims.squash (ApplyTT @x2 Tm_unit))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x1 @x2)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f))


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash (~p) -> Prims.prop))
;   (f: (_: Prims.squash (~p) -> Prims.squash (q ()))).
;   (* - Could not prove post-condition *)
;   (p \/ ~p) /\
;   (forall (any_result: Prims.unit) (s_np: Prims.squash (~p)).
;       (* - Could not prove post-condition *)
;       forall (b: Prims.squash (~p)) (any_result: Prims.squash (q ())). q () ==> p \/ q ())
; Context: While encoding a query
; While typechecking the top-level declaration ‘let or_intro_right’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0))
       (HasType @x2 (Tm_arrow_8ebf163ef0b8f2652c129ced12fe358f @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(109,4-113,38)
      (and
       ;; def=FStar.Classical.Sugar.fst(36,18-36,26); use=FStar.Classical.Sugar.fst(111,18-111,20)
       (or
        label_1
        ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(109,19-109,20)
        (Valid
         ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(109,19-109,20)
         @x0)
        ;; def=FStar.Classical.Sugar.fst(109,21-109,25); use=FStar.Classical.Sugar.fst(111,18-111,20)
        (not
         ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(109,23-109,24)
         (Valid
          ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(109,23-109,24)
          @x0)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(109,4-113,38)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Prims.unit)
          ;; def=FStar.Classical.Sugar.fst(109,4-113,38); use=FStar.Classical.Sugar.fst(109,4-113,38)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
             ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(113,31-113,37)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(113,31-113,37)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (Prims.squash (ApplyTT @x1 Tm_unit)))
                    ;; def=FStar.Classical.Sugar.fst(107,38-107,43); use=FStar.Classical.Sugar.fst(113,31-113,32)
                    (Valid
                     ;; def=FStar.Classical.Sugar.fst(107,38-107,43); use=FStar.Classical.Sugar.fst(113,31-113,32)
                     (ApplyTT @x1 Tm_unit)))
                   ;; def=FStar.Classical.Sugar.fst(110,18-110,28); use=FStar.Classical.Sugar.fst(113,31-113,37)
                   (or
                    label_2
                    ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(110,19-110,20)
                    (Valid
                     ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(110,19-110,20)
                     @x0)
                    ;; def=FStar.Classical.Sugar.fst(110,24-110,27); use=FStar.Classical.Sugar.fst(113,31-113,37)
                    (Valid
                     ;; def=FStar.Classical.Sugar.fst(110,24-110,27); use=FStar.Classical.Sugar.fst(113,31-113,37)
                     (ApplyTT @x1 Tm_unit))))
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

; QUERY ID: (FStar.Classical.Sugar.or_intro_right, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash (~p) -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash (~p)).
;     (* - Subtyping check failed\n  - Expected type Prims.squash (~p) got type Prims.unit *) ~p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let or_intro_right’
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
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_71288ab8647c964142b2f2e55b7e671d @x0)))
      ;; def=FStar.Classical.Sugar.fst(109,4-113,38); use=FStar.Classical.Sugar.fst(109,4-113,38)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_953a6e4e702e848a7213bd619baaa22d @x0))
         ;; def=FStar.Classical.Sugar.fst(106,18-106,22); use=FStar.Classical.Sugar.fst(107,40-107,42)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(106,18-106,22); use=FStar.Classical.Sugar.fst(109,4-113,38)
          (not
           ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(106,20-106,21)
           (Valid
            ;; def=FStar.Classical.Sugar.fst(105,9-105,10); use=FStar.Classical.Sugar.fst(106,20-106,21)
            @x0))))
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

; QUERY ID: (FStar.Classical.Sugar.or_intro_right, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (left: (_: Prims.unit -> Prims.squash p)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.Sugar.and_intro’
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
   ;; def=FStar.Classical.Sugar.fsti(152,0-157,27); use=FStar.Classical.Sugar.fsti(152,0-157,27)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0)))
      ;; def=FStar.Classical.Sugar.fsti(153,11-157,27); use=FStar.Classical.Sugar.fsti(153,11-157,27)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fsti(153,9-153,10); use=FStar.Classical.Sugar.fsti(156,41-156,43)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fsti(153,9-153,10); use=FStar.Classical.Sugar.fsti(154,18-154,19)
          (Valid
           ;; def=FStar.Classical.Sugar.fsti(153,9-153,10); use=FStar.Classical.Sugar.fsti(154,18-154,19)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.and_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: squash p -> squash (q ())
(declare-fun Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a (Term Term) Term)
; interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a
;;; Fact-ids: Name FStar.Classical.Sugar.implies_intro; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Classical.Sugar.fst(90,4-90,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x1 @x2))
     (and
      ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Classical.Sugar.fst(90,4-90,17)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Prims.squash (ApplyTT @x2 Tm_unit))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x1 @x2)))
    :qid FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
  :named FStar.Classical.Sugar_interpretation_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
; kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a
;;; Fact-ids: Name FStar.Classical.Sugar.implies_intro; Namespace FStar.Classical.Sugar
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(125,12-125,42); use=FStar.Classical.Sugar.fst(90,4-90,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
  :named kinding_Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (f: (_: Prims.unit -> Prims.squash p))
;   (g: (_: Prims.squash p -> Prims.squash (q ()))).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash p).
;     f () == b ==>
;     p /\ (forall (any_result: Prims.unit) (any_result: Prims.squash (q ())). q () ==> p /\ q ())
; Context: While encoding a query
; While typechecking the top-level declaration ‘let and_intro’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0))
       (HasType @x3 (Tm_arrow_36744ec2bebaa1df70c685d99b77ef4a @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.Sugar.fst(121,3-121,22)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.squash @x0))
          ;; def=FStar.Classical.Sugar.fst(121,8-121,15); use=FStar.Classical.Sugar.fst(121,8-121,15)
          (= (ApplyTT @x2 Tm_unit) @x4))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.Sugar.fst(121,3-121,22)
         (and
          ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(121,20-121,22)
          (or
           label_1
           ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(119,18-119,19)
           (Valid
            ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(119,18-119,19)
            @x0))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(121,3-121,22)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.Sugar.fst(121,3-121,22)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.squash (ApplyTT @x1 Tm_unit)))
                 ;; def=FStar.Classical.Sugar.fst(119,35-119,40); use=FStar.Classical.Sugar.fst(121,19-121,20)
                 (Valid
                  ;; def=FStar.Classical.Sugar.fst(119,35-119,40); use=FStar.Classical.Sugar.fst(121,19-121,20)
                  (ApplyTT @x1 Tm_unit)))
                ;; def=FStar.Classical.Sugar.fst(120,16-120,26); use=FStar.Classical.Sugar.fst(121,19-121,22)
                (and
                 ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(121,19-121,22)
                 (or
                  label_2
                  ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(120,17-120,18)
                  (Valid
                   ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(120,17-120,18)
                   @x0))
                 ;; def=FStar.Classical.Sugar.fst(120,22-120,25); use=FStar.Classical.Sugar.fst(121,19-121,22)
                 (or
                  label_3
                  ;; def=FStar.Classical.Sugar.fst(120,22-120,25); use=FStar.Classical.Sugar.fst(121,19-121,22)
                  (Valid
                   ;; def=FStar.Classical.Sugar.fst(120,22-120,25); use=FStar.Classical.Sugar.fst(121,19-121,22)
                   (ApplyTT @x1 Tm_unit)))))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.Classical.Sugar.and_intro, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (f: (_: Prims.unit -> Prims.squash p)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p).
;     (* - Subtyping check failed\n  - Expected type Prims.squash p got type Prims.unit *) p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let and_intro’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
       (HasType @x2 (Tm_arrow_e5bf96e6b202d44baf035cb07df2da84 @x0)))
      ;; def=FStar.Classical.Sugar.fst(121,3-121,22); use=FStar.Classical.Sugar.fst(121,3-121,22)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x0))
         ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(119,37-119,39)
         (or
          label_1
          ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(117,18-117,19)
          (Valid
           ;; def=FStar.Classical.Sugar.fst(116,9-116,10); use=FStar.Classical.Sugar.fst(117,18-117,19)
           @x0)))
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

; QUERY ID: (FStar.Classical.Sugar.and_intro, 3)
; STATUS: unsat
