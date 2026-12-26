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
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_913239c2cf9dc8a14e1f047e0206138d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
      (implies
       ;; def=FStar.Classical.fst(19,19-19,20); use=FStar.Classical.fst(19,19-19,20)
       (Valid
        ;; def=FStar.Classical.fst(19,19-19,20); use=FStar.Classical.fst(19,19-19,20)
        @x2)
       ;; def=FStar.Classical.fst(19,22-19,23); use=FStar.Classical.fst(19,22-19,23)
       (Valid
        ;; def=FStar.Classical.fst(19,22-19,23); use=FStar.Classical.fst(19,22-19,23)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_interpretation_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
; haseq for Tm_refine_913239c2cf9dc8a14e1f047e0206138d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))))
    :qid haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
; Encoding query formula : forall (a: Prims.prop) (b: Prims.prop) (impl: Prims.squash (a ==> b)) (sx: Prims.squash a).
;   (* - Could not prove post-condition *) b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let impl_to_arrow’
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
       (HasType @x3 (Prims.squash @x0)))
      ;; def=FStar.Classical.fst(19,22-19,23); use=FStar.Classical.fst(19,34-19,36)
      (or
       label_1
       ;; def=FStar.Classical.fst(19,22-19,23); use=FStar.Classical.fst(19,22-19,23)
       (Valid
        ;; def=FStar.Classical.fst(19,22-19,23); use=FStar.Classical.fst(19,22-19,23)
        @x1)))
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

; QUERY ID: (FStar.Classical.impl_to_arrow, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: squash a -> squash b
(declare-fun Tm_arrow_52a443f9c5c3ac711219b878d562ee7a (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_913239c2cf9dc8a14e1f047e0206138d (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_52a443f9c5c3ac711219b878d562ee7a
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fst(19,4-19,17)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_0a072959e7be7be61159772bf968ea07
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))))
    :qid haseqTm_refine_0a072959e7be7be61159772bf968ea07))
  :named haseqTm_refine_0a072959e7be7be61159772bf968ea07))
; haseq for Tm_refine_913239c2cf9dc8a14e1f047e0206138d
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))))
    :qid haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named haseqTm_refine_913239c2cf9dc8a14e1f047e0206138d))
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
 (! ;; def=FStar.Classical.fsti(29,20-29,24); use=FStar.Classical.fst(19,4-19,17)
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
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,47-636,55)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,47-636,48)
       (BoxBool_proj_0 @x1)
       ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
       (Valid
        ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2)))
    :qid refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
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
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.impl_to_arrow; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(29,34-29,43); use=FStar.Classical.fst(19,4-19,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
  :named refinement_kinding_Tm_refine_913239c2cf9dc8a14e1f047e0206138d))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Prims.prop) (b: Prims.prop) (f: (_: Prims.squash a -> Prims.squash b)).
;   (* - Could not prove post-condition *)
;   forall (any_result: b: Prims.bool{b <==> a}) (k: Prims.pure_post (Prims.squash (a ==> b))).
;     (forall (x: Prims.squash (a ==> b)). {:pattern Prims.guard_free (k x)} k x) ==>
;     (any_result == true ==>
;       a /\ (forall (any_result: Prims.unit) (any_result: Prims.squash b). b ==> a ==> b)) /\
;     (~(any_result = true) ==> (forall (b: Prims.bool). any_result == b ==> a ==> b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let arrow_to_impl’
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
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_52a443f9c5c3ac711219b878d562ee7a @x0 @x1)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(22,2-22,24)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (Prims.pure_post U_zero (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1)))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Classical.fst(22,2-22,24)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(22,2-22,24)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(22,2-22,24)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Classical.fst(22,2-22,24)
            (and
             (implies
              ;; def=FStar.Classical.fst(21,19-22,6); use=FStar.Classical.fst(22,5-22,6)
              (= @x3 (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(22,2-22,24)
              (and
               ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(22,14-22,16)
               (or
                label_1
                ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                (Valid
                 ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                 @x0))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(22,2-22,24)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 Prims.unit)
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(22,2-22,24)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Prims.squash @x1))
                      ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                      (Valid
                       ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                       @x1)
                      ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                      (Valid
                       ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                       @x0))
                     ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(22,12-22,16)
                     (or
                      label_2
                      ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                      (Valid
                       ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                       @x1)))
                    :qid @query.5)))
                 :qid @query.4))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Classical.fst(22,2-22,24)
              (not
               ;; def=FStar.Classical.fst(21,19-22,6); use=FStar.Classical.fst(22,5-22,6)
               (= @x3 (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(22,2-22,24)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Classical.fst(21,19-22,24); use=FStar.Classical.fst(22,5-22,24)
                  (= @x3 @x5)
                  ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                  (Valid
                   ;; def=FStar.Classical.fst(21,19-21,20); use=FStar.Classical.fst(21,19-21,20)
                   @x0))
                 ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(22,22-22,24)
                 (or
                  label_3
                  ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                  (Valid
                   ;; def=FStar.Classical.fst(21,22-21,23); use=FStar.Classical.fst(21,22-21,23)
                   @x1)))
                :qid @query.6)))))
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

; QUERY ID: (FStar.Classical.arrow_to_impl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,40-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,40-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(28,4-28,14)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(28,4-28,14)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.fst(28,19-28,20); use=FStar.Classical.fst(28,19-28,20)
           (Valid
            ;; def=FStar.Classical.fst(28,19-28,20); use=FStar.Classical.fst(28,19-28,20)
            @x2))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(28,4-28,14)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(28,4-28,14)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2)))
    :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; haseq for Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,40-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0))))
    :qid haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; _: squash p -> Lemma (ensures q)
(declare-fun Tm_arrow_5a09d816ec17554127b9c87c7b2c083f (Term Term) Term)
; kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,17-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named kinding_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,17-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named FStar.Classical_pre_typing_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
; interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(41,17-41,47); use=FStar.Classical.fst(28,4-28,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(41,17-41,47); use=FStar.Classical.fst(28,4-28,14)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))
  :named FStar.Classical_interpretation_Tm_arrow_5a09d816ec17554127b9c87c7b2c083f))


; Encoding query formula : forall (p: Prims.prop)
;   (q: Prims.prop)
;   (f: (_: Prims.squash p -> FStar.Pervasives.Lemma (ensures q))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (p ==> q) ==> p pure_result) ==>
;     (forall (b: Prims.squash (p ==> q)) (any_result: Prims.squash (p ==> q)). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let impl_intro’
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
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_5a09d816ec17554127b9c87c7b2c083f @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(28,25-28,57)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.Classical.fst(28,16-28,17); use=FStar.Classical.fst(28,16-28,17)
               (Valid
                ;; def=FStar.Classical.fst(28,16-28,17); use=FStar.Classical.fst(28,16-28,17)
                @x0)
               ;; def=FStar.Classical.fst(28,19-28,20); use=FStar.Classical.fst(28,19-28,20)
               (or
                label_2
                ;; def=FStar.Classical.fst(28,19-28,20); use=FStar.Classical.fst(28,19-28,20)
                (Valid
                 ;; def=FStar.Classical.fst(28,19-28,20); use=FStar.Classical.fst(28,19-28,20)
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(28,25-28,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(28,25-28,57)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(28,25-28,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(28,25-28,57)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(28,25-28,57)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(28,25-28,57)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_913239c2cf9dc8a14e1f047e0206138d @x0 @x1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(28,25-28,57)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(28,25-28,57)
                (ApplyTT @x3 @x5)))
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

; QUERY ID: (FStar.Classical.impl_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
(push) ;; push{1
; universe local constant
(declare-fun uu___71 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_7dd46764c570dbbe56fd4347aea2c401 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(50,20-50,58); use=FStar.Classical.fst(30,4-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(50,20-50,58); use=FStar.Classical.fst(30,4-30,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(30,4-30,17)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(30,4-30,17)
       (and
        ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(30,4-30,17)
        (Valid
         ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(30,4-30,17)
         (ApplyTT @x2 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(30,4-30,17)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Classical.fsti(50,52-50,57); use=FStar.Classical.fst(30,4-30,17)
            (Valid
             ;; def=FStar.Classical.fsti(50,52-50,57); use=FStar.Classical.fst(30,4-30,17)
             (ApplyTT @x4 @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(30,4-30,17)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(30,4-30,17)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; haseq for Tm_refine_7dd46764c570dbbe56fd4347aea2c401
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(50,20-50,58); use=FStar.Classical.fst(30,4-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2))))
    :qid haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
; x: a -> Lemma (requires p x) (ensures q x)
(declare-fun Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 (Term Term Term Universe) Term)
; kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(30,19-30,20); use=FStar.Classical.fst(30,4-30,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(30,19-30,20); use=FStar.Classical.fst(30,4-30,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Classical_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(30,19-30,20); use=FStar.Classical.fst(30,4-30,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fst(30,19-30,20); use=FStar.Classical.fst(30,4-30,20)
      (forall ((@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(30,4-30,17)
          (Valid
           ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(30,4-30,17)
           (ApplyTT @x1 @x5))
          (HasType @x5 @x2))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x1 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; _: squash (p x) -> squash (q x)
(declare-fun Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 (Term Term Term) Term)
; kinding_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
  :named kinding_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x2 @x3 @x4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
  :named FStar.Classical_pre_typing_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
; interpretation_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(31,2-31,42)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash (ApplyTT @x1 @x2)))
         (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT @x3 @x2))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x1 @x2 @x3)))
    :qid FStar.Classical_interpretation_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
  :named FStar.Classical_interpretation_Tm_arrow_baa6f7b24897804dd3239f30f81c9e81))
(declare-fun Tm_refine_6fd10f179933de83a0d259d4cfea5eba (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6fd10f179933de83a0d259d4cfea5eba))
  :named refinement_kinding_Tm_refine_6fd10f179933de83a0d259d4cfea5eba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(31,2-31,42)
      (implies
       ;; def=FStar.Classical.fst(31,17-31,22); use=FStar.Classical.fst(31,2-31,42)
       (Valid
        ;; def=FStar.Classical.fst(31,17-31,22); use=FStar.Classical.fst(31,2-31,42)
        (ApplyTT @x2 @x3))
       ;; def=FStar.Classical.fst(31,24-31,29); use=FStar.Classical.fst(31,2-31,42)
       (Valid
        ;; def=FStar.Classical.fst(31,24-31,29); use=FStar.Classical.fst(31,2-31,42)
        (ApplyTT @x4 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6fd10f179933de83a0d259d4cfea5eba))
  :named refinement_interpretation_Tm_refine_6fd10f179933de83a0d259d4cfea5eba))
; haseq for Tm_refine_6fd10f179933de83a0d259d4cfea5eba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(31,2-31,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x0 @x1 @x2))))
    :qid haseqTm_refine_6fd10f179933de83a0d259d4cfea5eba))
  :named haseqTm_refine_6fd10f179933de83a0d259d4cfea5eba))

; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (q: (_: a -> Prims.prop))
;   (f: (x: a -> FStar.Pervasives.Lemma (requires p x) (ensures q x)))
;   (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (p x ==> q x) ==> p pure_result) ==>
;     (forall (h: Prims.squash (p x)). (* - Could not prove post-condition *) p x) /\
;     (forall (any_result: (_: Prims.squash (p x) -> Prims.squash (q x)))
;         (any_result: Prims.squash (p x ==> q x))
;         (any_result: Prims.squash (p x ==> q x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let move_requires’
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
       (HasType @x0 (Tm_type uu___71))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___71))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___71))
       (HasType @x3 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x0 @x2 uu___71))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(31,2-31,42)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              (implies
               ;; def=FStar.Classical.fsti(52,13-52,16); use=FStar.Classical.fst(31,2-31,42)
               (Valid
                ;; def=FStar.Classical.fsti(52,13-52,16); use=FStar.Classical.fst(31,2-31,42)
                (ApplyTT @x1 @x4))
               ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Classical.fst(31,2-31,42)
               (or
                label_2
                ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Classical.fst(31,2-31,42)
                (Valid
                 ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Classical.fst(31,2-31,42)
                 (ApplyTT @x2 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(31,2-31,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(31,2-31,42)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(31,2-31,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(31,2-31,42)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(31,2-31,42)
         (and
          ;; def=FStar.Classical.fst(31,2-31,42); use=FStar.Classical.fst(31,2-31,42)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Prims.squash (ApplyTT @x1 @x4)))
             ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(31,39-31,40)
             (or
              label_3
              ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(31,39-31,40)
              (Valid
               ;; def=FStar.Classical.fsti(50,36-50,41); use=FStar.Classical.fst(31,39-31,40)
               (ApplyTT @x1 @x4))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(31,2-31,42)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Tm_arrow_baa6f7b24897804dd3239f30f81c9e81 @x1 @x4 @x2))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(31,2-31,42)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x1 @x4 @x2))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(31,2-31,42)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (Tm_refine_6fd10f179933de83a0d259d4cfea5eba @x1 @x4 @x2))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(31,2-31,42)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(31,2-31,42)
                    (ApplyTT @x5 @x8)))
                  :qid @query.6)))
               :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.move_requires, 1)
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
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fsti(93,35-93,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fsti(93,35-93,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fsti(93,35-93,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fsti(93,35-93,44)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fsti(93,56-93,61)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash p -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) p
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.impl_intro_gen’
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
   ;; def=FStar.Classical.fsti(93,0-94,24); use=FStar.Classical.fsti(93,0-94,24)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.prop) (HasType @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0)))
      ;; def=FStar.Classical.fsti(93,24-94,24); use=FStar.Classical.fsti(93,24-94,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.squash @x0))
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
         ;; def=FStar.Classical.fsti(93,21-93,22); use=FStar.Classical.fsti(93,65-93,67)
         (or
          label_1
          ;; def=FStar.Classical.fsti(93,21-93,22); use=FStar.Classical.fsti(93,35-93,36)
          (Valid
           ;; def=FStar.Classical.fsti(93,21-93,22); use=FStar.Classical.fsti(93,35-93,36)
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

; QUERY ID: (FStar.Classical.impl_intro_gen, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: squash p -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_d60058614d6d8dd54590aca21c01d92c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(39,4-39,18)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(39,4-39,18)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(39,4-39,18)
           (Valid
            ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(39,4-39,18)
            (ApplyTT @x2 Tm_unit)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(39,4-39,18)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(39,4-39,18)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
    :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; haseq for Tm_refine_d60058614d6d8dd54590aca21c01d92c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0))))
    :qid haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
; _: squash p -> Lemma (ensures q ())
(declare-fun Tm_arrow_07794d156b4d35133a80018e1577c78d (Term Term) Term)
; kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(39,4-39,18)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))

; Encoding query formula : forall (p: Prims.prop)
;   (q: (_: Prims.squash p -> Prims.prop))
;   (f: (_: Prims.squash p -> FStar.Pervasives.Lemma (ensures q ()))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (p ==> q ()) ==> p pure_result) ==>
;     (forall (any_result: b: Prims.bool{b <==> p}) (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (any_result == true ==>
;           p /\ (forall (any_result: Prims.unit) (pure_result: Prims.unit). q () ==> k pure_result)) /\
;         (~(any_result = true) ==>
;           (forall (b: Prims.bool).
;               any_result == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let impl_intro_gen’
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
       (HasType @x2 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(40,2-40,24)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
               (Valid
                ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
                @x0)
               ;; def=FStar.Classical.fsti(94,19-94,23); use=FStar.Classical.fst(40,2-40,24)
               (or
                label_2
                ;; def=FStar.Classical.fsti(94,19-94,23); use=FStar.Classical.fst(40,2-40,24)
                (Valid
                 ;; def=FStar.Classical.fsti(94,19-94,23); use=FStar.Classical.fst(40,2-40,24)
                 (ApplyTT @x1 Tm_unit)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,2-40,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,2-40,24)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,2-40,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,2-40,24)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(40,2-40,24)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Classical.fst(40,2-40,24)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Classical.fst(40,2-40,24)
                (forall ((@x6 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Classical.fst(40,2-40,24)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Classical.fst(40,2-40,24)
                    (ApplyTT @x3 @x6))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(40,2-40,24)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(40,2-40,24)
                    (ApplyTT @x5 @x6)))
                  :weight 0
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.5)))
               ;; def=Prims.fst(355,2-355,39); use=FStar.Classical.fst(40,2-40,24)
               (and
                (implies
                 ;; def=FStar.Classical.fst(39,20-40,6); use=FStar.Classical.fst(40,5-40,6)
                 (= @x4 (BoxBool true))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(40,2-40,24)
                 (and
                  ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(40,14-40,16)
                  (or
                   label_3
                   ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
                   (Valid
                    ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
                    @x0))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(40,2-40,24)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.unit)
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(40,12-40,13)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.unit)
                         ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(40,12-40,13)
                         (Valid
                          ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(40,12-40,13)
                          (ApplyTT @x1 Tm_unit)))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,12-40,13)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(40,12-40,13)
                         (ApplyTT @x5 @x7)))
                       :qid @query.7)))
                    :qid @query.6))))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Classical.fst(40,2-40,24)
                 (not
                  ;; def=FStar.Classical.fst(39,20-40,6); use=FStar.Classical.fst(40,5-40,6)
                  (= @x4 (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(40,2-40,24)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.bool)
                     ;; def=FStar.Classical.fst(39,20-40,24); use=FStar.Classical.fst(40,5-40,24)
                     (= @x4 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(40,2-40,24)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(40,2-40,24)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(40,2-40,24)
                        (ApplyTT @x5 @x7)))
                      :qid @query.9)))
                   :qid @query.8)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.impl_intro_gen, 2)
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
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(39,4-39,18)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(40,2-40,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (p: Prims.prop) (q: (_: Prims.squash p -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (_: Prims.squash p) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) p
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let impl_intro_gen’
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
      ;; def=FStar.Classical.fst(40,2-40,24); use=FStar.Classical.fst(40,2-40,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.squash @x0))
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
         ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,4-39,18)
         (or
          label_1
          ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
          (Valid
           ;; def=FStar.Classical.fst(39,20-39,21); use=FStar.Classical.fst(39,20-39,21)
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

; QUERY ID: (FStar.Classical.impl_intro_gen, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.indefinite_description (Universe Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
; free var typing
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,11-632,33); use=Prims.fst(632,11-632,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (HasType
      (Prims.indefinite_description @u0 @x1 @x2)
      (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x2 @x1)))
    :pattern ((Prims.indefinite_description @u0 @x1 @x2))
    :qid typing_Prims.indefinite_description))
  :named typing_Prims.indefinite_description))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
(push) ;; push{1
; universe local constant
(declare-fun uu___31 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; x: a -> squash (p x)
(declare-fun Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 (Term Term Universe) Term)
; kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(42,23-42,24); use=FStar.Classical.fst(42,4-42,24)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(42,23-42,24); use=FStar.Classical.fst(42,4-42,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x2 @x3 @u4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named FStar.Classical_pre_typing_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
; interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(42,23-42,24); use=FStar.Classical.fst(42,4-42,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fst(42,23-42,24); use=FStar.Classical.fst(42,4-42,24)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
(declare-fun Tm_refine_046ba43582955f928b7ec2e8d4738ea6 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_046ba43582955f928b7ec2e8d4738ea6))
  :named refinement_kinding_Tm_refine_046ba43582955f928b7ec2e8d4738ea6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=FStar.Classical.fst(43,2-46,6)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=FStar.Classical.fst(43,2-46,6)
       (BoxBool_proj_0 @x1)
       ;; def=FStar.Classical.fst(43,5-43,21); use=FStar.Classical.fst(43,2-46,6)
       (exists ((@x5 Term))
        (! (and
          (HasType @x5 @x3)
          ;; def=FStar.Classical.fst(43,15-43,21); use=FStar.Classical.fst(43,2-46,6)
          (not
           ;; def=FStar.Classical.fst(43,16-43,21); use=FStar.Classical.fst(43,2-46,6)
           (Valid
            ;; def=FStar.Classical.fst(43,16-43,21); use=FStar.Classical.fst(43,2-46,6)
            (ApplyTT @x4 @x5))))
         :qid refinement_interpretation_Tm_refine_046ba43582955f928b7ec2e8d4738ea6.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_046ba43582955f928b7ec2e8d4738ea6))
  :named refinement_interpretation_Tm_refine_046ba43582955f928b7ec2e8d4738ea6))
; haseq for Tm_refine_046ba43582955f928b7ec2e8d4738ea6
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 @u0 @x1 @x2))))
    :qid haseqTm_refine_046ba43582955f928b7ec2e8d4738ea6))
  :named haseqTm_refine_046ba43582955f928b7ec2e8d4738ea6))
(declare-fun Tm_refine_04bad212fe88db6f09a6fd853ea1a53b (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(43,2-46,6)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(43,2-46,6)
         (Valid
          ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(43,2-46,6)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; haseq for Tm_refine_04bad212fe88db6f09a6fd853ea1a53b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2))))
    :qid haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))


(declare-fun Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))
  :named refinement_kinding_Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.Classical.fst(44,39-44,45); use=FStar.Classical.fst(43,2-46,6)
      (not
       ;; def=FStar.Classical.fst(44,40-44,45); use=FStar.Classical.fst(43,2-46,6)
       (Valid
        ;; def=FStar.Classical.fst(44,40-44,45); use=FStar.Classical.fst(43,2-46,6)
        (ApplyTT @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))
  :named refinement_interpretation_Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))
; haseq for Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d @u0 @x1 @x2))))
    :qid haseqTm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))
  :named haseqTm_refine_44a7109f432d9ce5f80417ba8b1a6f7d))


(declare-fun Tm_abs_c9e1002c3f26ea3012743a85cb834c16 (Term Universe Term) Term)
; typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(44,39-44,45); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 @u1 @x2))
    :qid typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
  :named typing_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
; interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(44,39-44,45); use=FStar.Classical.fst(43,2-46,6)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x1 @u2 @x3) @x0)
     (Prims.l_not (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))
  :named interpretation_Tm_abs_c9e1002c3f26ea3012743a85cb834c16))











; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> Prims.squash (p x))).
;   (* - Could not prove post-condition *)
;   forall (any_result: b: Prims.bool{b <==> (exists (x: a). ~(p x))})
;     (k: Prims.pure_post (Prims.squash (forall (x: a). p x))).
;     (forall (x: Prims.squash (forall (x: a). p x)). {:pattern Prims.guard_free (k x)} k x) ==>
;     (any_result == true ==>
;       (exists (x: a). ~(p x)) /\
;       (forall (any_result: p: (_: a -> Prims.prop){exists (x: a). p x}).
;           (fun x -> ~(p x)) == any_result ==>
;           (forall (any_result: x: a{~(p x)}).
;               Prims.indefinite_description (fun x -> ~(p x)) == any_result ==>
;               (forall (return_val: x: a{~(p x)}).
;                   return_val == Prims.indefinite_description (fun x -> ~(p x)) ==>
;                   Prims.indefinite_description (fun x -> ~(p x)) == return_val ==>
;                   (forall (any_result:
;                       Prims.squash (p (Prims.indefinite_description (fun x -> ~(p x))))).
;                       p (Prims.indefinite_description (fun x -> ~(p x))) ==> (forall (x: a). p x))))
;       )) /\
;     (~(any_result = true) ==> (forall (b: Prims.bool). any_result == b ==> (forall (x: a). p x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_intro_gtot’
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
       (HasType @x0 (Tm_type uu___31))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___31))
       (HasType @x2 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___31)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(43,2-46,6)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_046ba43582955f928b7ec2e8d4738ea6 uu___31 @x0 @x1))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (Prims.pure_post U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___31 @x0 @x1)))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Classical.fst(43,2-46,6)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(43,2-46,6)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Classical.fst(43,2-46,6)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Classical.fst(43,2-46,6)
            (and
             (implies
              ;; def=FStar.Classical.fst(43,5-43,21); use=FStar.Classical.fst(43,5-43,21)
              (= @x3 (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(43,2-46,6)
              (and
               ;; def=Prims.fst(632,63-632,76); use=FStar.Classical.fst(44,39-44,45)
               (or
                label_1
                ;; def=Prims.fst(632,63-632,76); use=FStar.Classical.fst(44,39-44,45)
                (exists ((@x5 Term))
                 (! (and
                   (HasType @x5 @x0)
                   ;; def=FStar.Classical.fst(44,39-44,45); use=FStar.Classical.fst(44,39-44,45)
                   (not
                    ;; def=FStar.Classical.fst(44,40-44,45); use=FStar.Classical.fst(44,40-44,45)
                    (Valid
                     ;; def=FStar.Classical.fst(44,40-44,45); use=FStar.Classical.fst(44,40-44,45)
                     (ApplyTT @x1 @x5))))
                  :qid @query.4)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(43,2-46,6)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_refine_6f7ed314c16302398e68803a14017f08 uu___31 @x0))
                   ;; def=Prims.fst(632,46-632,47); use=FStar.Classical.fst(43,2-46,6)
                   (= (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1) @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(43,2-46,6)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d uu___31 @x1 @x0))
                      ;; def=Prims.fst(633,9-633,23); use=FStar.Classical.fst(44,6-44,46)
                      (=
                       (Prims.indefinite_description
                        uu___31
                        @x0
                        (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1))
                       @x6))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Classical.fst(43,2-46,6)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Tm_refine_44a7109f432d9ce5f80417ba8b1a6f7d uu___31 @x1 @x0))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Classical.fst(43,2-46,6)
                         (=
                          @x7
                          (Prims.indefinite_description
                           uu___31
                           @x0
                           (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1)))
                         ;; def=FStar.Classical.fsti(167,55-167,56); use=FStar.Classical.fst(43,2-46,6)
                         (=
                          (Prims.indefinite_description
                           uu___31
                           @x0
                           (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1))
                          @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(43,2-46,6)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType
                             @x8
                             (Prims.squash
                              (ApplyTT
                               @x1
                               (Prims.indefinite_description
                                uu___31
                                @x0
                                (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1)))))
                            ;; def=FStar.Classical.fsti(167,63-167,66); use=FStar.Classical.fst(44,4-44,5)
                            (Valid
                             ;; def=FStar.Classical.fsti(167,63-167,66); use=FStar.Classical.fst(44,4-44,5)
                             (ApplyTT
                              @x1
                              (Prims.indefinite_description
                               uu___31
                               @x0
                               (Tm_abs_c9e1002c3f26ea3012743a85cb834c16 @x0 uu___31 @x1)))))
                           ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(44,4-44,46)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 @x0)
                              ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(44,4-44,46)
                              (or
                               label_2
                               ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(44,4-44,46)
                               (Valid
                                ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(44,4-44,46)
                                (ApplyTT @x1 @x9))))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Classical.fst(43,2-46,6)
              (not
               ;; def=FStar.Classical.fst(43,5-43,21); use=FStar.Classical.fst(43,5-43,21)
               (= @x3 (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(43,2-46,6)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Classical.fst(43,5-46,6); use=FStar.Classical.fst(43,5-46,6)
                  (= @x3 @x5))
                 ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(46,4-46,6)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(46,4-46,6)
                    (or
                     label_3
                     ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(46,4-46,6)
                     (Valid
                      ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(46,4-46,6)
                      (ApplyTT @x1 @x6))))
                   :qid @query.11)))
                :qid @query.10)))))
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

; QUERY ID: (FStar.Classical.forall_intro_gtot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; x: a -> squash (p x)
(declare-fun Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 (Term Term Universe) Term)
(declare-fun Tm_refine_04bad212fe88db6f09a6fd853ea1a53b (Universe Term Term) Term)
; interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,59)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Prims.squash (ApplyTT @x2 @x4))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named FStar.Classical_interpretation_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
; haseq for Tm_refine_04bad212fe88db6f09a6fd853ea1a53b
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(42,4-42,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2))))
    :qid haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named haseqTm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(167,24-167,66); use=FStar.Classical.fsti(167,58-167,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
  :named kinding_Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4))
; refinement_interpretation
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(42,4-42,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(42,4-42,21)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(42,4-42,21)
         (Valid
          ;; def=FStar.Classical.fsti(168,21-168,24); use=FStar.Classical.fst(42,4-42,21)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_interpretation_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
; refinement kinding
;;; Fact-ids: Name FStar.Classical.forall_intro_gtot; Namespace FStar.Classical
(assert
 (! ;; def=FStar.Classical.fsti(168,6-168,24); use=FStar.Classical.fst(42,4-42,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
  :named refinement_kinding_Tm_refine_04bad212fe88db6f09a6fd853ea1a53b))
(push) ;; push{1
; universe local constant
(declare-fun uu___46 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> Prims.squash (p x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). p x) ==> p pure_result) ==>
;     (forall (b: Prims.squash (forall (x: a). p x)) (any_result: Prims.squash (forall (x: a). p x)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_forall_intro_gtot’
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
       (HasType @x0 (Tm_type uu___46))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___46))
       (HasType @x2 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___46)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(49,2-49,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Classical.fsti(173,12-173,32); use=FStar.Classical.fst(49,2-49,27)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Classical.fsti(173,28-173,31); use=FStar.Classical.fst(49,2-49,27)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(173,28-173,31); use=FStar.Classical.fst(49,2-49,27)
                  (Valid
                   ;; def=FStar.Classical.fsti(173,28-173,31); use=FStar.Classical.fst(49,2-49,27)
                   (ApplyTT @x1 @x5))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(49,2-49,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(49,2-49,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(49,2-49,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(49,2-49,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(49,2-49,27)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___46 @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(49,2-49,27)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___46 @x0 @x1))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(49,2-49,27)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(49,2-49,27)
                (ApplyTT @x3 @x5)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Classical.lemma_forall_intro_gtot, 1)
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


; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> Prims.squash (p x))) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p x ==> p pure_result) ==>
;     (forall (b: Prims.squash (p x)) (any_result: Prims.squash (p x)). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gtot_to_lemma’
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
       (HasType @x0 (Tm_type uu___41))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___41))
       (HasType @x2 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___41))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(51,30-51,33)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Classical.fsti(177,80-177,85); use=FStar.Classical.fst(51,30-51,33)
              (or
               label_2
               ;; def=FStar.Classical.fsti(177,80-177,85); use=FStar.Classical.fst(51,30-51,33)
               (Valid
                ;; def=FStar.Classical.fsti(177,80-177,85); use=FStar.Classical.fst(51,30-51,33)
                (ApplyTT @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(51,30-51,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(51,30-51,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(51,30-51,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(51,30-51,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(51,30-51,33)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Prims.squash (ApplyTT @x1 @x3)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(51,30-51,33)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 (Prims.squash (ApplyTT @x1 @x3)))
               ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(51,30-51,33)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(51,30-51,33)
                (ApplyTT @x4 @x6)))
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

; QUERY ID: (FStar.Classical.gtot_to_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___61 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_839524df17f415c122f40f00685d3fe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(196,60-196,71); use=FStar.Classical.fst(59,4-59,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(196,60-196,71); use=FStar.Classical.fst(59,4-59,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(59,4-59,16)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(59,4-59,16)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Classical.fsti(196,66-196,71); use=FStar.Classical.fst(59,4-59,16)
           (Valid
            ;; def=FStar.Classical.fsti(196,66-196,71); use=FStar.Classical.fst(59,4-59,16)
            (ApplyTT @x2 @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(59,4-59,16)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(59,4-59,16)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
; haseq for Tm_refine_839524df17f415c122f40f00685d3fe6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(196,60-196,71); use=FStar.Classical.fst(59,4-59,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1))))
    :qid haseqTm_refine_839524df17f415c122f40f00685d3fe6))
  :named haseqTm_refine_839524df17f415c122f40f00685d3fe6))
; x: a -> Lemma (ensures p x)
(declare-fun Tm_arrow_a0c9732714047c19b36b2602922778b6 (Term Term Universe) Term)
; kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(59,18-59,19); use=FStar.Classical.fst(59,4-59,19)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named kinding_Tm_arrow_a0c9732714047c19b36b2602922778b6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(59,18-59,19); use=FStar.Classical.fst(59,4-59,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x2 @x3 @u4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named FStar.Classical_pre_typing_Tm_arrow_a0c9732714047c19b36b2602922778b6))
; interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(59,18-59,19); use=FStar.Classical.fst(59,4-59,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fst(59,18-59,19); use=FStar.Classical.fst(59,4-59,19)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6))
  :named FStar.Classical_interpretation_Tm_arrow_a0c9732714047c19b36b2602922778b6))




(declare-fun Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 (Term Term Universe Term) Term)
; typing_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(60,32-60,35); use=FStar.Classical.fst(60,32-60,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 @x0 @x1 @u2 @x3)
     (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 @u2))
    :pattern ((Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 @x0 @x1 @u2 @x3))
    :qid typing_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7))
  :named typing_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7))
; interpretation_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(60,32-60,35); use=FStar.Classical.fst(60,32-60,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 @x1 @x2 @u3 @x4) @x0) (ApplyTT @x4 @x0))
    :pattern ((ApplyTT (Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 @x1 @x2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7))
  :named interpretation_Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7))
; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (f: (x: a -> FStar.Pervasives.Lemma (ensures p x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). p x) ==> p pure_result) ==>
;     (forall (b: (x: a -> Prims.squash (p x))).
;         (fun x -> f x <: Prims.squash (p x)) == b ==>
;         (forall (b: Prims.squash (forall (x: a). p x))
;             (any_result: Prims.squash (forall (x: a). p x)).
;             p any_result))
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
       (HasType @x0 (Tm_type uu___61))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___61))
       (HasType @x2 (Tm_arrow_a0c9732714047c19b36b2602922778b6 @x0 @x1 uu___61)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(59,26-61,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(59,26-61,27)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=FStar.Classical.fsti(197,28-197,31); use=FStar.Classical.fst(59,26-61,27)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(197,28-197,31); use=FStar.Classical.fst(59,26-61,27)
                  (Valid
                   ;; def=FStar.Classical.fsti(197,28-197,31); use=FStar.Classical.fst(59,26-61,27)
                   (ApplyTT @x1 @x5))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(59,26-61,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(59,26-61,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(59,26-61,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(59,26-61,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(59,26-61,27)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_e7ed1d247ba7645a8fdd2a13e77e0fe4 @x0 @x1 uu___61))
             ;; def=FStar.Classical.fst(60,6-60,35); use=FStar.Classical.fst(60,6-60,35)
             (= (Tm_abs_ac251829286a1ed5c0c79b5c7018c8a7 @x0 @x1 uu___61 @x2) @x4))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(59,26-61,27)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___61 @x0 @x1))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(59,26-61,27)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_04bad212fe88db6f09a6fd853ea1a53b uu___61 @x0 @x1))
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(59,26-61,27)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(59,26-61,27)
                   (ApplyTT @x3 @x6)))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Classical.forall_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun FStar.Classical.forall_intro (Universe Term Term Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___93 () Universe)
; universe local constant
(declare-fun uu___94 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; x: a -> _: b x -> prop
(declare-fun Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 (Term Term Universe Universe) Term)
; kinding_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(231,20-231,23); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
  :named kinding_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(231,20-231,23); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x2 @x3 @u4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
  :named FStar.Classical_pre_typing_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
; interpretation_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(231,20-231,23); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.Classical.fsti(231,20-231,23); use=FStar.Classical.fst(68,4-68,21)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (ApplyTT @x2 @x5)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Classical_interpretation_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(231,20-231,23); use=FStar.Classical.fst(68,4-68,21)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x1 @x2 @u3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
  :named FStar.Classical_interpretation_Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69))
(declare-fun Tm_refine_5371598411540690bf72d88407113f43 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Classical.fst(68,4-68,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5371598411540690bf72d88407113f43 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5371598411540690bf72d88407113f43 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5371598411540690bf72d88407113f43))
  :named refinement_kinding_Tm_refine_5371598411540690bf72d88407113f43))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Classical.fst(68,4-68,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5371598411540690bf72d88407113f43 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(68,4-68,18)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(68,4-68,18)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Classical.fsti(232,36-232,43); use=FStar.Classical.fst(68,4-68,18)
           (Valid
            ;; def=FStar.Classical.fsti(232,36-232,43); use=FStar.Classical.fst(68,4-68,18)
            (ApplyTT (ApplyTT @x2 @x3) @x4)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(68,4-68,18)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(68,4-68,18)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_5371598411540690bf72d88407113f43.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5371598411540690bf72d88407113f43 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5371598411540690bf72d88407113f43))
  :named refinement_interpretation_Tm_refine_5371598411540690bf72d88407113f43))
; haseq for Tm_refine_5371598411540690bf72d88407113f43
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Classical.fst(68,4-68,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5371598411540690bf72d88407113f43 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5371598411540690bf72d88407113f43 @x0 @x1 @x2))))
    :qid haseqTm_refine_5371598411540690bf72d88407113f43))
  :named haseqTm_refine_5371598411540690bf72d88407113f43))
; x: a -> y: b x -> Lemma (ensures p x y)
(declare-fun Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 (Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,23-232,26); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x0 @x1 @x2 @u3 @u4)
     (Tm_type (U_max @u3 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x0 @x1 @x2 @u3 @u4)
       (Tm_type (U_max @u3 @u4))))
    :qid kinding_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
  :named kinding_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,23-232,26); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x2 @x3 @x4 @u5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.Classical_pre_typing_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
  :named FStar.Classical_pre_typing_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
; interpretation_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,23-232,26); use=FStar.Classical.fst(68,4-68,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x1 @x2 @x3 @u4 @u5))
     (and
      ;; def=FStar.Classical.fsti(232,23-232,26); use=FStar.Classical.fst(68,4-68,21)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 (ApplyTT @x2 @x6)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x6) @x7)
          (Tm_refine_5371598411540690bf72d88407113f43 @x3 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Classical_interpretation_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(232,23-232,26); use=FStar.Classical.fst(68,4-68,21)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Classical_interpretation_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x1 @x2 @x3 @u4 @u5)))
    :qid FStar.Classical_interpretation_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
  :named FStar.Classical_interpretation_Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815))
(declare-fun Tm_refine_836deb8f9e65c901e34b482bc581e98c (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(69,17-69,47); use=FStar.Classical.fst(69,17-69,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_836deb8f9e65c901e34b482bc581e98c))
  :named refinement_kinding_Tm_refine_836deb8f9e65c901e34b482bc581e98c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(69,17-69,47); use=FStar.Classical.fst(69,17-69,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(69,17-69,47)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(69,17-69,22)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Classical.fst(69,23-69,47); use=FStar.Classical.fst(69,17-69,22)
           (forall ((@x7 Term))
            (! (implies
              (HasType @x7 (ApplyTT @x3 @x4))
              ;; def=FStar.Classical.fst(69,41-69,46); use=FStar.Classical.fst(69,17-69,22)
              (Valid
               ;; def=FStar.Classical.fst(69,41-69,46); use=FStar.Classical.fst(69,17-69,22)
               (ApplyTT (ApplyTT @x5 @x4) @x7)))
             :qid refinement_interpretation_Tm_refine_836deb8f9e65c901e34b482bc581e98c.2)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(69,17-69,47)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(69,17-69,47)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_836deb8f9e65c901e34b482bc581e98c.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_836deb8f9e65c901e34b482bc581e98c))
  :named refinement_interpretation_Tm_refine_836deb8f9e65c901e34b482bc581e98c))
; haseq for Tm_refine_836deb8f9e65c901e34b482bc581e98c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(69,17-69,47); use=FStar.Classical.fst(69,17-69,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_836deb8f9e65c901e34b482bc581e98c))
  :named haseqTm_refine_836deb8f9e65c901e34b482bc581e98c))
; x: a -> Lemma (ensures forall (y: b x). p x y)
(declare-fun Tm_arrow_61298386060831b9e5998d11dae9c7ea (Term Universe Term Term Universe) Term)
; kinding_Tm_arrow_61298386060831b9e5998d11dae9c7ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(68,20-69,47); use=FStar.Classical.fst(69,12-69,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x0 @u1 @x2 @x3 @u4) (Tm_type @u4))
    :pattern
     ((HasType (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x0 @u1 @x2 @x3 @u4) (Tm_type @u4)))
    :qid kinding_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
  :named kinding_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(68,20-69,47); use=FStar.Classical.fst(69,12-69,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x2 @u3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x2 @u3 @x4 @x5 @u6)))
    :qid FStar.Classical_pre_typing_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
  :named FStar.Classical_pre_typing_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
; interpretation_Tm_arrow_61298386060831b9e5998d11dae9c7ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(68,20-69,47); use=FStar.Classical.fst(69,12-69,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=FStar.Classical.fst(68,20-69,47); use=FStar.Classical.fst(69,12-69,47)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (Tm_refine_836deb8f9e65c901e34b482bc581e98c @u2 @x3 @x6 @x4)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Classical_interpretation_Tm_arrow_61298386060831b9e5998d11dae9c7ea.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x1 @u2 @x3 @x4 @u5)))
    :qid FStar.Classical_interpretation_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
  :named FStar.Classical_interpretation_Tm_arrow_61298386060831b9e5998d11dae9c7ea))
(declare-fun Tm_abs_9893727992f99b36e8a597d7884c7bd5 (Term Universe Term Term Term) Term)
; tot_fun_Tm_abs_9893727992f99b36e8a597d7884c7bd5
;;; Fact-ids: 
(assert (! true :named tot_fun_Tm_abs_9893727992f99b36e8a597d7884c7bd5))
; interpretation_Tm_abs_9893727992f99b36e8a597d7884c7bd5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(69,59-69,77); use=FStar.Classical.fst(69,59-69,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_9893727992f99b36e8a597d7884c7bd5 @x1 @u2 @x3 @x4 @x5) @x0)
     (FStar.Classical.forall_intro @u2 (ApplyTT @x3 @x0) (ApplyTT @x4 @x0) (ApplyTT @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_9893727992f99b36e8a597d7884c7bd5 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_9893727992f99b36e8a597d7884c7bd5))
  :named interpretation_Tm_abs_9893727992f99b36e8a597d7884c7bd5))
; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (p: (x: a -> _: b x -> Prims.prop))
;   (f: (x: a -> y: b x -> FStar.Pervasives.Lemma (ensures p x y))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a) (y: b x). p x y) ==> p pure_result) ==>
;     (forall (b: (x: a -> FStar.Pervasives.Lemma (ensures forall (y: b x). p x y))).
;         (fun x -> FStar.Classical.forall_intro (f x)) == b ==>
;         (forall (pure_result: Prims.unit). (forall (x: a) (y: b x). p x y) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_intro_2’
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
       (HasType @x0 (Tm_type uu___93))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___94 uu___93))
       (HasType @x2 (Tm_arrow_a732d52c302d6bb3c9f440a75a3b1a69 @x0 @x1 uu___93 uu___94))
       (HasType @x3 (Tm_arrow_c4d4ce78e1868d95eb3edcf26c535815 @x0 @x1 @x2 uu___93 uu___94)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(68,31-70,16)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Classical.fst(68,31-70,16)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and (HasType @x6 @x0) (HasType @x7 (ApplyTT @x1 @x6)))
                 ;; def=FStar.Classical.fsti(233,37-233,42); use=FStar.Classical.fst(68,31-70,16)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(233,37-233,42); use=FStar.Classical.fst(68,31-70,16)
                  (Valid
                   ;; def=FStar.Classical.fsti(233,37-233,42); use=FStar.Classical.fst(68,31-70,16)
                   (ApplyTT (ApplyTT @x2 @x6) @x7))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(68,31-70,16)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(68,31-70,16)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(68,31-70,16)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(68,31-70,16)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(68,31-70,16)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_61298386060831b9e5998d11dae9c7ea @x0 uu___94 @x1 @x2 uu___93))
             ;; def=FStar.Classical.fst(69,6-69,77); use=FStar.Classical.fst(69,6-69,77)
             (= (Tm_abs_9893727992f99b36e8a597d7884c7bd5 @x0 uu___94 @x1 @x2 @x3) @x5))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(70,2-70,14)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Prims.unit)
                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(70,2-70,14)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 @x0)
                   ;; def=FStar.Classical.fst(69,23-69,47); use=FStar.Classical.fst(70,2-70,14)
                   (forall ((@x8 Term))
                    (! (implies
                      (HasType @x8 (ApplyTT @x1 @x7))
                      ;; def=FStar.Classical.fst(69,41-69,46); use=FStar.Classical.fst(70,2-70,14)
                      (Valid
                       ;; def=FStar.Classical.fst(69,41-69,46); use=FStar.Classical.fst(70,2-70,14)
                       (ApplyTT (ApplyTT @x2 @x7) @x8)))
                     :qid @query.7)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(70,2-70,14)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(70,2-70,14)
                (ApplyTT @x4 @x6)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Classical.forall_intro_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun FStar.Classical.forall_intro_2 (Universe Universe Term Term Term Term) Term)
; x: a -> _: b x -> Prims.GTot Type
(declare-fun Tm_arrow_d03c051aa46936e82f072d79b53c705a (Term Term Universe Universe Universe) Term)
; interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x1 @x2 @u3 @u4 @u5))
     (and
      ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 (ApplyTT @x2 @x6)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (Tm_type @u3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x1 @x2 @u3 @u4 @u5)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
  :named FStar.Pervasives_interpretation_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
; kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a
;;; Fact-ids: Name FStar.Pervasives.dtuple3; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple3; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(599,14-599,74); use=FStar.Pervasives.fsti(599,53-599,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 @u2 @u3 @u4)
     (Tm_type (U_max (U_max @u3 (U_succ @u2)) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 @u2 @u3 @u4)
       (Tm_type (U_max (U_max @u3 (U_succ @u2)) @u4))))
    :qid kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
  :named kinding_Tm_arrow_d03c051aa46936e82f072d79b53c705a))
(push) ;; push{1
; universe local constant
(declare-fun uu___137 () Universe)
; universe local constant
(declare-fun uu___138 () Universe)
; universe local constant
(declare-fun uu___139 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; x: a -> y: b x -> z: c x y -> prop
(declare-fun
 Tm_arrow_6e795b4dda3eb256c1b131524421b0ea
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u3 @u5) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u3 @u5) @u4))))
    :qid kinding_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
  :named kinding_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.Classical_pre_typing_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
  :named FStar.Classical_pre_typing_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
; interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x7 @x1)
          (HasType @x8 (ApplyTT @x2 @x7))
          (HasType @x9 (ApplyTT (ApplyTT @x3 @x7) @x8)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.Classical_interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Classical_interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea.2))
      ;; def=FStar.Classical.fsti(250,23-250,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 (ApplyTT @x2 @x7)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Classical_interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.Classical_interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
  :named FStar.Classical_interpretation_Tm_arrow_6e795b4dda3eb256c1b131524421b0ea))
(declare-fun Tm_refine_1d01c5a03e84dca978d9b99a8c492799 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,42-251,57); use=FStar.Classical.fst(74,4-74,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1d01c5a03e84dca978d9b99a8c492799))
  :named refinement_kinding_Tm_refine_1d01c5a03e84dca978d9b99a8c492799))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,42-251,57); use=FStar.Classical.fst(74,4-74,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(74,4-74,18)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(74,4-74,18)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Classical.fsti(251,48-251,57); use=FStar.Classical.fst(74,4-74,18)
           (Valid
            ;; def=FStar.Classical.fsti(251,48-251,57); use=FStar.Classical.fst(74,4-74,18)
            (ApplyTT (ApplyTT (ApplyTT @x2 @x3) @x4) @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(74,4-74,18)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(74,4-74,18)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_1d01c5a03e84dca978d9b99a8c492799.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d01c5a03e84dca978d9b99a8c492799))
  :named refinement_interpretation_Tm_refine_1d01c5a03e84dca978d9b99a8c492799))
; haseq for Tm_refine_1d01c5a03e84dca978d9b99a8c492799
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,42-251,57); use=FStar.Classical.fst(74,4-74,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d01c5a03e84dca978d9b99a8c492799))
  :named haseqTm_refine_1d01c5a03e84dca978d9b99a8c492799))
; x: a -> y: b x -> z: c x y -> Lemma (ensures p x y z)
(declare-fun
 Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc
 (Term Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (HasType
     (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x0 @x1 @x2 @x3 @u4 @u5 @u6)
     (Tm_type (U_max (U_max @u4 @u6) @u5)))
    :pattern
     ((HasType
       (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x0 @x1 @x2 @x3 @u4 @u5 @u6)
       (Tm_type (U_max (U_max @u4 @u6) @u5))))
    :qid kinding_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
  :named kinding_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x2 @x3 @x4 @x5 @u6 @u7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x2 @x3 @x4 @x5 @u6 @u7 @u8)))
    :qid FStar.Classical_pre_typing_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
  :named FStar.Classical_pre_typing_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
; interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x1 @x2 @x3 @x4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x8 @x1)
          (HasType @x9 (ApplyTT @x2 @x8))
          (HasType @x10 (ApplyTT (ApplyTT @x3 @x8) @x9)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10)
          (Tm_refine_1d01c5a03e84dca978d9b99a8c492799 @x4 @x8 @x9 @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Classical_interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 @x1) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Classical_interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc.2))
      ;; def=FStar.Classical.fsti(251,23-251,38); use=FStar.Classical.fst(74,4-74,21)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 @x1) (HasType @x9 (ApplyTT @x2 @x8)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Classical_interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x1 @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.Classical_interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
  :named FStar.Classical_interpretation_Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc))
(declare-fun Tm_refine_2f03cbe316e52165cbdff6af163566c9 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(75,17-75,60); use=FStar.Classical.fst(75,17-75,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2f03cbe316e52165cbdff6af163566c9))
  :named refinement_kinding_Tm_refine_2f03cbe316e52165cbdff6af163566c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(75,17-75,60); use=FStar.Classical.fst(75,17-75,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(75,17-75,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(75,17-75,22)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Classical.fst(75,23-75,60); use=FStar.Classical.fst(75,17-75,22)
           (forall ((@x9 Term) (@x10 Term))
            (! (implies
              (and (HasType @x9 (ApplyTT @x4 @x5)) (HasType @x10 (ApplyTT (ApplyTT @x6 @x5) @x9)))
              ;; def=FStar.Classical.fst(75,52-75,59); use=FStar.Classical.fst(75,17-75,22)
              (Valid
               ;; def=FStar.Classical.fst(75,52-75,59); use=FStar.Classical.fst(75,17-75,22)
               (ApplyTT (ApplyTT (ApplyTT @x7 @x5) @x9) @x10)))
             :qid refinement_interpretation_Tm_refine_2f03cbe316e52165cbdff6af163566c9.2)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(75,17-75,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(75,17-75,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_2f03cbe316e52165cbdff6af163566c9.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2f03cbe316e52165cbdff6af163566c9))
  :named refinement_interpretation_Tm_refine_2f03cbe316e52165cbdff6af163566c9))
; haseq for Tm_refine_2f03cbe316e52165cbdff6af163566c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(75,17-75,60); use=FStar.Classical.fst(75,17-75,60)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2f03cbe316e52165cbdff6af163566c9))
  :named haseqTm_refine_2f03cbe316e52165cbdff6af163566c9))
; x: a -> Lemma (ensures forall (y: b x) (z: c x y). p x y z)
(declare-fun
 Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7
 (Term Universe Universe Term Term Term Universe)
 Term)
; kinding_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(74,20-75,60); use=FStar.Classical.fst(75,12-75,60)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (HasType (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x0 @u1 @u2 @x3 @x4 @x5 @u6) (Tm_type @u6))
    :pattern
     ((HasType (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x0 @u1 @u2 @x3 @x4 @x5 @u6) (Tm_type @u6)))
    :qid kinding_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
  :named kinding_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(74,20-75,60); use=FStar.Classical.fst(75,12-75,60)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x2 @u3 @u4 @x5 @x6 @x7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x2 @u3 @u4 @x5 @x6 @x7 @u8)))
    :qid FStar.Classical_pre_typing_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
  :named FStar.Classical_pre_typing_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
; interpretation_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(74,20-75,60); use=FStar.Classical.fst(75,12-75,60)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x1 @u2 @u3 @x4 @x5 @x6 @u7))
     (and
      ;; def=FStar.Classical.fst(74,20-75,60); use=FStar.Classical.fst(75,12-75,60)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 @x1)
         (HasType
          (ApplyTT @x0 @x8)
          (Tm_refine_2f03cbe316e52165cbdff6af163566c9 @u2 @u3 @x4 @x8 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Classical_interpretation_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x1 @u2 @u3 @x4 @x5 @x6 @u7)))
    :qid FStar.Classical_interpretation_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
  :named FStar.Classical_interpretation_Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7))
(declare-fun
 Tm_abs_471ecb46192bf9f609dd82d936c2d029
 (Term Universe Universe Term Term Term Term)
 Term)
; tot_fun_Tm_abs_471ecb46192bf9f609dd82d936c2d029
;;; Fact-ids: 
(assert (! true :named tot_fun_Tm_abs_471ecb46192bf9f609dd82d936c2d029))
; interpretation_Tm_abs_471ecb46192bf9f609dd82d936c2d029
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(75,72-75,92); use=FStar.Classical.fst(75,72-75,92)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_471ecb46192bf9f609dd82d936c2d029 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0)
     (FStar.Classical.forall_intro_2
      @u2
      @u3
      (ApplyTT @x4 @x0)
      (ApplyTT @x5 @x0)
      (ApplyTT @x6 @x0)
      (ApplyTT @x7 @x0)))
    :pattern ((ApplyTT (Tm_abs_471ecb46192bf9f609dd82d936c2d029 @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_471ecb46192bf9f609dd82d936c2d029))
  :named interpretation_Tm_abs_471ecb46192bf9f609dd82d936c2d029))
; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (c: (x: a -> y: b x -> Type))
;   (p: (x: a -> y: b x -> z: c x y -> Prims.prop))
;   (f: (x: a -> y: b x -> z: c x y -> FStar.Pervasives.Lemma (ensures p x y z))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: b x) (z: c x y). p x y z) ==> p pure_result) ==>
;     (forall (b: (x: a -> FStar.Pervasives.Lemma (ensures forall (y: b x) (z: c x y). p x y z))).
;         (fun x -> FStar.Classical.forall_intro_2 (f x)) == b ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: b x) (z: c x y). p x y z) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_intro_3’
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
       (HasType @x0 (Tm_type uu___137))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___138 uu___137))
       (HasType @x2 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 uu___139 uu___137 uu___138))
       (HasType
        @x3
        (Tm_arrow_6e795b4dda3eb256c1b131524421b0ea @x0 @x1 @x2 uu___137 uu___138 uu___139))
       (HasType
        @x4
        (Tm_arrow_932338e1a0f22f3d0a0449e7900da7dc @x0 @x1 @x2 @x3 uu___137 uu___138 uu___139)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(74,34-76,16)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Classical.fsti(252,12-252,56); use=FStar.Classical.fst(74,34-76,16)
              (forall ((@x7 Term) (@x8 Term) (@x9 Term))
               (! (implies
                 (and
                  (HasType @x7 @x0)
                  (HasType @x8 (ApplyTT @x1 @x7))
                  (HasType @x9 (ApplyTT (ApplyTT @x2 @x7) @x8)))
                 ;; def=FStar.Classical.fsti(252,48-252,55); use=FStar.Classical.fst(74,34-76,16)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(252,48-252,55); use=FStar.Classical.fst(74,34-76,16)
                  (Valid
                   ;; def=FStar.Classical.fsti(252,48-252,55); use=FStar.Classical.fst(74,34-76,16)
                   (ApplyTT (ApplyTT (ApplyTT @x3 @x7) @x8) @x9))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(74,34-76,16)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(74,34-76,16)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(74,34-76,16)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(74,34-76,16)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(74,34-76,16)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (Tm_arrow_36ac6e467e10e02160c8e155fd7fcfb7 @x0 uu___138 uu___139 @x1 @x2 @x3 uu___137))
             ;; def=FStar.Classical.fst(75,6-75,92); use=FStar.Classical.fst(75,6-75,92)
             (= (Tm_abs_471ecb46192bf9f609dd82d936c2d029 @x0 uu___138 uu___139 @x1 @x2 @x3 @x4) @x6))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(76,2-76,14)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(76,2-76,14)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=FStar.Classical.fst(75,23-75,60); use=FStar.Classical.fst(76,2-76,14)
                   (forall ((@x9 Term) (@x10 Term))
                    (! (implies
                      (and
                       (HasType @x9 (ApplyTT @x1 @x8))
                       (HasType @x10 (ApplyTT (ApplyTT @x2 @x8) @x9)))
                      ;; def=FStar.Classical.fst(75,52-75,59); use=FStar.Classical.fst(76,2-76,14)
                      (Valid
                       ;; def=FStar.Classical.fst(75,52-75,59); use=FStar.Classical.fst(76,2-76,14)
                       (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
                     :qid @query.7)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(76,2-76,14)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(76,2-76,14)
                (ApplyTT @x5 @x7)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Classical.forall_intro_3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted function symbol for impure function
(declare-fun
 FStar.Classical.forall_intro_3
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; x: a -> y: b x -> z: c x y -> Prims.GTot Type
(declare-fun
 Tm_arrow_97c26461f23c38e9079c4cf201f813be
 (Term Term Term Universe Universe Universe Universe)
 Term)
; interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be
;;; Fact-ids: Name FStar.Pervasives.dtuple4; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple4; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(605,3-606,46); use=FStar.Pervasives.fsti(606,10-606,46)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_97c26461f23c38e9079c4cf201f813be @x1 @x2 @x3 @u4 @u5 @u6 @u7))
     (and
      ;; def=FStar.Pervasives.fsti(605,3-606,46); use=FStar.Pervasives.fsti(606,10-606,46)
      (forall ((@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x8 @x1)
          (HasType @x9 (ApplyTT @x2 @x8))
          (HasType @x10 (ApplyTT (ApplyTT @x3 @x8) @x9)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10) (Tm_type @u4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x8) @x9) @x10))
        :qid FStar.Pervasives_interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(605,3-606,46); use=FStar.Pervasives.fsti(606,10-606,46)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 @x1) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Pervasives_interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be.2))
      ;; def=FStar.Pervasives.fsti(605,3-606,46); use=FStar.Pervasives.fsti(606,10-606,46)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 @x1) (HasType @x9 (ApplyTT @x2 @x8)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Pervasives_interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_97c26461f23c38e9079c4cf201f813be @x1 @x2 @x3 @u4 @u5 @u6 @u7)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be))
  :named FStar.Pervasives_interpretation_Tm_arrow_97c26461f23c38e9079c4cf201f813be))
; kinding_Tm_arrow_97c26461f23c38e9079c4cf201f813be
;;; Fact-ids: Name FStar.Pervasives.dtuple4; Namespace FStar.Pervasives; Name FStar.Pervasives.Mkdtuple4; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(605,3-606,46); use=FStar.Pervasives.fsti(606,10-606,46)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (HasType
     (Tm_arrow_97c26461f23c38e9079c4cf201f813be @x0 @x1 @x2 @u3 @u4 @u5 @u6)
     (Tm_type (U_max (U_max (U_max @u4 (U_succ @u3)) @u6) @u5)))
    :pattern
     ((HasType
       (Tm_arrow_97c26461f23c38e9079c4cf201f813be @x0 @x1 @x2 @u3 @u4 @u5 @u6)
       (Tm_type (U_max (U_max (U_max @u4 (U_succ @u3)) @u6) @u5))))
    :qid kinding_Tm_arrow_97c26461f23c38e9079c4cf201f813be))
  :named kinding_Tm_arrow_97c26461f23c38e9079c4cf201f813be))
(push) ;; push{1
; universe local constant
(declare-fun uu___195 () Universe)
; universe local constant
(declare-fun uu___196 () Universe)
; universe local constant
(declare-fun uu___197 () Universe)
; universe local constant
(declare-fun uu___198 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; x: a -> y: b x -> z: c x y -> w: d x y z -> prop
(declare-fun
 Tm_arrow_dad07198ef83b64b76359c852c6e5e34
 (Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_arrow_dad07198ef83b64b76359c852c6e5e34
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5)))
    :pattern
     ((HasType
       (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max (U_max @u4 @u7) @u6) @u5))))
    :qid kinding_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
  :named kinding_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)))
    :qid FStar.Classical_pre_typing_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
  :named FStar.Classical_pre_typing_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
; interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8))
     (and
      ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 (ApplyTT @x2 @x9))
          (HasType @x11 (ApplyTT (ApplyTT @x3 @x9) @x10))
          (HasType @x12 (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x10) @x11)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x12) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x12))
        :qid FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34.2))
      ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 (ApplyTT @x2 @x9)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34.3))
      ;; def=FStar.Classical.fsti(271,23-271,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 (ApplyTT @x2 @x9))
          (HasType @x11 (ApplyTT (ApplyTT @x3 @x9) @x10)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34.4))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_dad07198ef83b64b76359c852c6e5e34 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)))
    :qid FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
  :named FStar.Classical_interpretation_Tm_arrow_dad07198ef83b64b76359c852c6e5e34))
(declare-fun Tm_refine_6783eedc4539aeb216ce6bf628f16995 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,56-272,73); use=FStar.Classical.fst(80,4-80,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6783eedc4539aeb216ce6bf628f16995))
  :named refinement_kinding_Tm_refine_6783eedc4539aeb216ce6bf628f16995))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,56-272,73); use=FStar.Classical.fst(80,4-80,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(80,4-80,18)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(80,4-80,18)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Classical.fsti(272,62-272,73); use=FStar.Classical.fst(80,4-80,18)
           (Valid
            ;; def=FStar.Classical.fsti(272,62-272,73); use=FStar.Classical.fst(80,4-80,18)
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x2 @x3) @x4) @x5) @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(80,4-80,18)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(80,4-80,18)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_6783eedc4539aeb216ce6bf628f16995.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6783eedc4539aeb216ce6bf628f16995))
  :named refinement_interpretation_Tm_refine_6783eedc4539aeb216ce6bf628f16995))
; haseq for Tm_refine_6783eedc4539aeb216ce6bf628f16995
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,56-272,73); use=FStar.Classical.fst(80,4-80,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6783eedc4539aeb216ce6bf628f16995))
  :named haseqTm_refine_6783eedc4539aeb216ce6bf628f16995))
; x: a -> y: b x -> z: c x y -> w: d x y z -> Lemma (ensures p x y z w)
(declare-fun
 Tm_arrow_2159b8b768ecbf3327b112983685af5b
 (Term Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_arrow_2159b8b768ecbf3327b112983685af5b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (HasType
     (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)
     (Tm_type (U_max (U_max (U_max @u5 @u8) @u7) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x0 @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)
       (Tm_type (U_max (U_max (U_max @u5 @u8) @u7) @u6))))
    :qid kinding_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
  :named kinding_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe)
     (@u10 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9 @u10))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x2 @x3 @x4 @x5 @x6 @u7 @u8 @u9 @u10)))
    :qid FStar.Classical_pre_typing_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
  :named FStar.Classical_pre_typing_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
; interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9))
     (and
      ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x10 Term) (@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x10 @x1)
          (HasType @x11 (ApplyTT @x2 @x10))
          (HasType @x12 (ApplyTT (ApplyTT @x3 @x10) @x11))
          (HasType @x13 (ApplyTT (ApplyTT (ApplyTT @x4 @x10) @x11) @x12)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x10) @x11) @x12) @x13)
          (Tm_refine_6783eedc4539aeb216ce6bf628f16995 @x5 @x10 @x11 @x12 @x13)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x10) @x11) @x12) @x13))
        :qid FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x10 Term))
       (! (implies (HasType @x10 @x1) (IsTotFun (ApplyTT @x0 @x10)))
        :pattern ((ApplyTT @x0 @x10))
        :qid FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b.2))
      ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x10 @x1) (HasType @x11 (ApplyTT @x2 @x10)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x10) @x11)))
        :pattern ((ApplyTT (ApplyTT @x0 @x10) @x11))
        :qid FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b.3))
      ;; def=FStar.Classical.fsti(272,23-272,52); use=FStar.Classical.fst(80,4-80,21)
      (forall ((@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x10 @x1)
          (HasType @x11 (ApplyTT @x2 @x10))
          (HasType @x12 (ApplyTT (ApplyTT @x3 @x10) @x11)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x10) @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x10) @x11) @x12))
        :qid FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b.4))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_2159b8b768ecbf3327b112983685af5b @x1 @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)))
    :qid FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
  :named FStar.Classical_interpretation_Tm_arrow_2159b8b768ecbf3327b112983685af5b))
(declare-fun
 Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(81,17-81,75); use=FStar.Classical.fst(81,17-81,75)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
  :named refinement_kinding_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(81,17-81,75); use=FStar.Classical.fst(81,17-81,75)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(81,17-81,75)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(81,17-81,22)
       (forall ((@x10 Term))
        (! (implies
          (and
           (HasType @x10 Prims.unit)
           ;; def=FStar.Classical.fst(81,23-81,75); use=FStar.Classical.fst(81,17-81,22)
           (forall ((@x11 Term) (@x12 Term) (@x13 Term))
            (! (implies
              (and
               (HasType @x11 (ApplyTT @x5 @x6))
               (HasType @x12 (ApplyTT (ApplyTT @x7 @x6) @x11))
               (HasType @x13 (ApplyTT (ApplyTT (ApplyTT @x8 @x6) @x11) @x12)))
              ;; def=FStar.Classical.fst(81,65-81,74); use=FStar.Classical.fst(81,17-81,22)
              (Valid
               ;; def=FStar.Classical.fst(81,65-81,74); use=FStar.Classical.fst(81,17-81,22)
               (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x9 @x6) @x11) @x12) @x13)))
             :qid refinement_interpretation_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e.2)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(81,17-81,75)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(81,17-81,75)
           (= @x10 @x1)))
         :qid refinement_interpretation_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e.1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
  :named refinement_interpretation_Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
; haseq for Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(81,17-81,75); use=FStar.Classical.fst(81,17-81,75)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
  :named haseqTm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e))
; x: a -> Lemma (ensures forall (y: b x) (z: c x y) (w: d x y z). p x y z w)
(declare-fun
 Tm_arrow_35d4df1004c5646571f360aa73e6ab8e
 (Term Universe Universe Universe Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(80,20-81,75); use=FStar.Classical.fst(81,12-81,75)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (HasType
     (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @u8)
     (Tm_type @u8))
    :pattern
     ((HasType
       (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @u8)
       (Tm_type @u8)))
    :qid kinding_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
  :named kinding_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(80,20-81,75); use=FStar.Classical.fst(81,12-81,75)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@u10 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @u10))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x2 @u3 @u4 @u5 @x6 @x7 @x8 @x9 @u10)))
    :qid FStar.Classical_pre_typing_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
  :named FStar.Classical_pre_typing_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
; interpretation_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(80,20-81,75); use=FStar.Classical.fst(81,12-81,75)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @u9))
     (and
      ;; def=FStar.Classical.fst(80,20-81,75); use=FStar.Classical.fst(81,12-81,75)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 @x1)
         (HasType
          (ApplyTT @x0 @x10)
          (Tm_refine_b9d7e7433e3f29f1741c6c66a8be9a8e @u2 @u3 @u4 @x5 @x10 @x6 @x7 @x8)))
        :pattern ((ApplyTT @x0 @x10))
        :qid FStar.Classical_interpretation_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @u9)))
    :qid FStar.Classical_interpretation_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
  :named FStar.Classical_interpretation_Tm_arrow_35d4df1004c5646571f360aa73e6ab8e))
(declare-fun
 Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f
 (Term Universe Universe Universe Term Term Term Term Term)
 Term)
; tot_fun_Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f
;;; Fact-ids: 
(assert (! true :named tot_fun_Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f))
; interpretation_Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(82,13-82,33); use=FStar.Classical.fst(82,13-82,33)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT (Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9) @x0)
     (FStar.Classical.forall_intro_3
      @u2
      @u3
      @u4
      (ApplyTT @x5 @x0)
      (ApplyTT @x6 @x0)
      (ApplyTT @x7 @x0)
      (ApplyTT @x8 @x0)
      (ApplyTT @x9 @x0)))
    :pattern
     ((ApplyTT (Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f))
  :named interpretation_Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f))
; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (c: (x: a -> y: b x -> Type))
;   (d: (x: a -> y: b x -> z: c x y -> Type))
;   (p: (x: a -> y: b x -> z: c x y -> w: d x y z -> Prims.prop))
;   (f: (x: a -> y: b x -> z: c x y -> w: d x y z -> FStar.Pervasives.Lemma (ensures p x y z w))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: a) (y: b x) (z: c x y) (w: d x y z). p x y z w) ==> p pure_result) ==>
;     (forall (b:
;         (x: a -> FStar.Pervasives.Lemma (ensures forall (y: b x) (z: c x y) (w: d x y z). p x y z w)
;         )).
;         (fun x -> FStar.Classical.forall_intro_3 (f x)) == b ==>
;         (forall (pure_result: Prims.unit).
;             (forall (x: a) (y: b x) (z: c x y) (w: d x y z). p x y z w) ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_intro_4’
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
       (HasType @x0 (Tm_type uu___195))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 uu___196 uu___195))
       (HasType @x2 (Tm_arrow_d03c051aa46936e82f072d79b53c705a @x0 @x1 uu___197 uu___195 uu___196))
       (HasType
        @x3
        (Tm_arrow_97c26461f23c38e9079c4cf201f813be @x0 @x1 @x2 uu___198 uu___195 uu___196 uu___197))
       (HasType
        @x4
        (Tm_arrow_dad07198ef83b64b76359c852c6e5e34
         @x0
         @x1
         @x2
         @x3
         uu___195
         uu___196
         uu___197
         uu___198))
       (HasType
        @x5
        (Tm_arrow_2159b8b768ecbf3327b112983685af5b
         @x0
         @x1
         @x2
         @x3
         @x4
         uu___195
         uu___196
         uu___197
         uu___198)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(80,37-84,16)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Classical.fsti(273,12-273,71); use=FStar.Classical.fst(80,37-84,16)
              (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
               (! (implies
                 (and
                  (HasType @x8 @x0)
                  (HasType @x9 (ApplyTT @x1 @x8))
                  (HasType @x10 (ApplyTT (ApplyTT @x2 @x8) @x9))
                  (HasType @x11 (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
                 ;; def=FStar.Classical.fsti(273,61-273,70); use=FStar.Classical.fst(80,37-84,16)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(273,61-273,70); use=FStar.Classical.fst(80,37-84,16)
                  (Valid
                   ;; def=FStar.Classical.fsti(273,61-273,70); use=FStar.Classical.fst(80,37-84,16)
                   (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x4 @x8) @x9) @x10) @x11))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(80,37-84,16)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(80,37-84,16)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(80,37-84,16)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(80,37-84,16)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Classical.fst(80,37-84,16)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType
              @x7
              (Tm_arrow_35d4df1004c5646571f360aa73e6ab8e
               @x0
               uu___196
               uu___197
               uu___198
               @x1
               @x2
               @x3
               @x4
               uu___195))
             ;; def=FStar.Classical.fst(81,6-82,33); use=FStar.Classical.fst(81,6-82,33)
             (=
              (Tm_abs_00cd07ecb2da0ffa4d940d3d8e4fcb9f
               @x0
               uu___196
               uu___197
               uu___198
               @x1
               @x2
               @x3
               @x4
               @x5)
              @x7))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(84,2-84,14)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.unit)
                ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(84,2-84,14)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 @x0)
                   ;; def=FStar.Classical.fst(81,23-81,75); use=FStar.Classical.fst(84,2-84,14)
                   (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                    (! (implies
                      (and
                       (HasType @x10 (ApplyTT @x1 @x9))
                       (HasType @x11 (ApplyTT (ApplyTT @x2 @x9) @x10))
                       (HasType @x12 (ApplyTT (ApplyTT (ApplyTT @x3 @x9) @x10) @x11)))
                      ;; def=FStar.Classical.fst(81,65-81,74); use=FStar.Classical.fst(84,2-84,14)
                      (Valid
                       ;; def=FStar.Classical.fst(81,65-81,74); use=FStar.Classical.fst(84,2-84,14)
                       (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x4 @x9) @x10) @x11) @x12)))
                     :qid @query.7)))
                  :qid @query.6)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(84,2-84,14)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(84,2-84,14)
                (ApplyTT @x6 @x8)))
              :qid @query.5)))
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

; QUERY ID: (FStar.Classical.forall_intro_4, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_839524df17f415c122f40f00685d3fe6 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,27-281,38); use=FStar.Classical.fst(86,4-86,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_kinding_Tm_refine_839524df17f415c122f40f00685d3fe6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,27-281,38); use=FStar.Classical.fst(86,4-86,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(86,4-86,21)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(86,4-86,21)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Classical.fsti(281,33-281,38); use=FStar.Classical.fst(86,4-86,21)
           (Valid
            ;; def=FStar.Classical.fsti(281,33-281,38); use=FStar.Classical.fst(86,4-86,21)
            (ApplyTT @x2 @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(86,4-86,21)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(86,4-86,21)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_839524df17f415c122f40f00685d3fe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
  :named refinement_interpretation_Tm_refine_839524df17f415c122f40f00685d3fe6))
; haseq for Tm_refine_839524df17f415c122f40f00685d3fe6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,27-281,38); use=FStar.Classical.fst(86,4-86,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_839524df17f415c122f40f00685d3fe6 @x0 @x1))))
    :qid haseqTm_refine_839524df17f415c122f40f00685d3fe6))
  :named haseqTm_refine_839524df17f415c122f40f00685d3fe6))
; x: a -> _: squash (p x) -> Lemma (ensures q x)
(declare-fun Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 (Term Term Term Universe) Term)
; kinding_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(86,4-86,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
  :named kinding_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(86,4-86,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
  :named FStar.Classical_pre_typing_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
; interpretation_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(86,4-86,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(86,4-86,24)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT @x2 @x5))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_839524df17f415c122f40f00685d3fe6 @x3 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Classical_interpretation_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(86,4-86,24)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
  :named FStar.Classical_interpretation_Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9))
(declare-fun Tm_refine_7dd46764c570dbbe56fd4347aea2c401 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(87,18-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_kinding_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(87,18-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(86,34-88,33)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(86,34-88,33)
       (and
        ;; def=FStar.Classical.fst(87,34-87,39); use=FStar.Classical.fst(86,34-88,33)
        (Valid
         ;; def=FStar.Classical.fst(87,34-87,39); use=FStar.Classical.fst(86,34-88,33)
         (ApplyTT @x2 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(86,34-88,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Classical.fst(87,50-87,55); use=FStar.Classical.fst(86,34-88,33)
            (Valid
             ;; def=FStar.Classical.fst(87,50-87,55); use=FStar.Classical.fst(86,34-88,33)
             (ApplyTT @x4 @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(86,34-88,33)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(86,34-88,33)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named refinement_interpretation_Tm_refine_7dd46764c570dbbe56fd4347aea2c401))
; haseq for Tm_refine_7dd46764c570dbbe56fd4347aea2c401
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(87,18-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x0 @x1 @x2))))
    :qid haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
  :named haseqTm_refine_7dd46764c570dbbe56fd4347aea2c401))
; x: a -> Lemma (requires p x) (ensures q x)
(declare-fun Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 (Term Term Term Universe) Term)
; kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(86,23-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named kinding_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(86,23-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Classical_pre_typing_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(86,23-87,56); use=FStar.Classical.fst(86,34-88,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fst(86,23-87,56); use=FStar.Classical.fst(86,34-88,33)
      (forall ((@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(86,34-88,33)
          (Valid
           ;; def=FStar.Classical.fst(87,34-87,39); use=FStar.Classical.fst(86,34-88,33)
           (ApplyTT @x1 @x5))
          (HasType @x5 @x2))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_7dd46764c570dbbe56fd4347aea2c401 @x1 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
  :named FStar.Classical_interpretation_Tm_arrow_dc6dcdbed21ee4b79f004d178611f360))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (q: (_: a -> Prims.prop))
;   (f: (x: a -> _: Prims.squash (p x) -> FStar.Pervasives.Lemma (ensures q x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). p x ==> q x) ==> p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           p x /\ (forall (pure_result: Prims.unit). q x ==> p pure_result) ==>
;           p x /\ (forall (any_result: Prims.unit) (pure_result: Prims.unit). q x ==> p pure_result)) /\
;     (forall (any_result: (x: a -> FStar.Pervasives.Lemma (requires p x) (ensures q x)))
;         (pure_result: Prims.unit).
;         (forall (x: a). p x ==> q x) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_impl_intro’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___78))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___78))
       (HasType @x3 (Tm_arrow_470eef90de38d5c1ab3f4559880ceaa9 @x0 @x1 @x2 uu___78)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(86,34-88,33)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Classical.fsti(282,12-282,35); use=FStar.Classical.fst(86,34-88,33)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 @x0)
                  ;; def=FStar.Classical.fsti(282,23-282,26); use=FStar.Classical.fst(86,34-88,33)
                  (Valid
                   ;; def=FStar.Classical.fsti(282,23-282,26); use=FStar.Classical.fst(86,34-88,33)
                   (ApplyTT @x1 @x6)))
                 ;; def=FStar.Classical.fsti(282,31-282,34); use=FStar.Classical.fst(86,34-88,33)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(282,31-282,34); use=FStar.Classical.fst(86,34-88,33)
                  (Valid
                   ;; def=FStar.Classical.fsti(282,31-282,34); use=FStar.Classical.fst(86,34-88,33)
                   (ApplyTT @x2 @x6))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(86,34-88,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(86,34-88,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(86,34-88,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(86,34-88,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(86,34-88,33)
         (and
          ;; def=FStar.Classical.fst(86,34-88,33); use=FStar.Classical.fst(86,34-88,33)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.fst(86,34-88,33)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.Classical.fst(87,34-87,39); use=FStar.Classical.fst(87,59-87,65)
                 (Valid
                  ;; def=FStar.Classical.fst(87,34-87,39); use=FStar.Classical.fst(87,59-87,65)
                  (ApplyTT @x1 @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(87,59-87,65)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x7 Prims.unit))
                     ;; def=FStar.Classical.fst(87,50-87,55); use=FStar.Classical.fst(87,59-87,65)
                     (or
                      label_4
                      ;; def=FStar.Classical.fst(87,50-87,55); use=FStar.Classical.fst(87,59-87,65)
                      (Valid
                       ;; def=FStar.Classical.fst(87,50-87,55); use=FStar.Classical.fst(87,59-87,65)
                       (ApplyTT @x2 @x5))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,65)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,65)
                     (ApplyTT @x6 @x7)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,65)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,65)
                      (ApplyTT @x6 @x7)))
                   :qid @query.6)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(87,59-87,65)
                (and
                 ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(87,63-87,65)
                 (or
                  label_5
                  ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(87,63-87,65)
                  (Valid
                   ;; def=FStar.Classical.fsti(281,20-281,23); use=FStar.Classical.fst(87,63-87,65)
                   (ApplyTT @x1 @x5)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(87,59-87,65)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 Prims.unit)
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(87,59-87,60)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.unit)
                        ;; def=FStar.Classical.fsti(281,33-281,38); use=FStar.Classical.fst(87,59-87,60)
                        (Valid
                         ;; def=FStar.Classical.fsti(281,33-281,38); use=FStar.Classical.fst(87,59-87,60)
                         (ApplyTT @x2 @x5)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,60)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(87,59-87,60)
                        (ApplyTT @x6 @x8)))
                      :qid @query.8)))
                   :qid @query.7))))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(86,34-88,33)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_dc6dcdbed21ee4b79f004d178611f360 @x1 @x0 @x2 uu___78))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(88,2-88,14)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(88,2-88,14)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 @x0)
                     ;; def=FStar.Classical.fsti(52,13-52,16); use=FStar.Classical.fst(88,2-88,14)
                     (Valid
                      ;; def=FStar.Classical.fsti(52,13-52,16); use=FStar.Classical.fst(88,2-88,14)
                      (ApplyTT @x1 @x7)))
                    ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Classical.fst(88,2-88,14)
                    (Valid
                     ;; def=FStar.Classical.fsti(52,21-52,24); use=FStar.Classical.fst(88,2-88,14)
                     (ApplyTT @x2 @x7)))
                   :qid @query.11)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(88,2-88,14)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(88,2-88,14)
                 (ApplyTT @x4 @x6)))
               :qid @query.10)))
            :qid @query.9))))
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

; QUERY ID: (FStar.Classical.forall_impl_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___85 () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; _: a -> _: unit -> prop
(declare-fun Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 (Term Universe) Term)
; kinding_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(291,17-291,21); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
  :named kinding_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(291,17-291,21); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x2 @u3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
  :named FStar.Classical_pre_typing_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
; interpretation_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(291,17-291,21); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x1 @u2))
     (and
      ;; def=FStar.Classical.fsti(291,17-291,21); use=FStar.Classical.fst(90,4-90,18)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 Prims.unit))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fsti(291,17-291,21); use=FStar.Classical.fst(90,4-90,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x1 @u2)))
    :qid FStar.Classical_interpretation_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
  :named FStar.Classical_interpretation_Tm_arrow_b2545b9f02ba33c26923aaa5aed89558))
(declare-fun Tm_refine_92100bd8153e4a7474471a6dfa836063 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(292,20-292,59); use=FStar.Classical.fst(90,4-90,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_92100bd8153e4a7474471a6dfa836063))
  :named refinement_kinding_Tm_refine_92100bd8153e4a7474471a6dfa836063))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(292,20-292,59); use=FStar.Classical.fst(90,4-90,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(90,4-90,15)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(90,4-90,15)
       (and
        ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(90,4-90,15)
        (Valid
         ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(90,4-90,15)
         (ApplyTT @x2 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(90,4-90,15)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Classical.fsti(292,50-292,58); use=FStar.Classical.fst(90,4-90,15)
            (Valid
             ;; def=FStar.Classical.fsti(292,50-292,58); use=FStar.Classical.fst(90,4-90,15)
             (ApplyTT (ApplyTT @x4 @x3) Tm_unit)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(90,4-90,15)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(90,4-90,15)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_92100bd8153e4a7474471a6dfa836063.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_92100bd8153e4a7474471a6dfa836063))
  :named refinement_interpretation_Tm_refine_92100bd8153e4a7474471a6dfa836063))
; haseq for Tm_refine_92100bd8153e4a7474471a6dfa836063
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(292,20-292,59); use=FStar.Classical.fst(90,4-90,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x0 @x1 @x2))))
    :qid haseqTm_refine_92100bd8153e4a7474471a6dfa836063))
  :named haseqTm_refine_92100bd8153e4a7474471a6dfa836063))
; x: a -> Lemma (requires p x) (ensures q x ())
(declare-fun Tm_arrow_b57de78c44028e9a5d4c108d2844b896 (Term Term Term Universe) Term)
; kinding_Tm_arrow_b57de78c44028e9a5d4c108d2844b896
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-90,18); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
  :named kinding_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-90,18); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
  :named FStar.Classical_pre_typing_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
; interpretation_Tm_arrow_b57de78c44028e9a5d4c108d2844b896
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-90,18); use=FStar.Classical.fst(90,4-90,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fst(90,17-90,18); use=FStar.Classical.fst(90,4-90,18)
      (forall ((@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(90,4-90,15)
          (Valid
           ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(90,4-90,15)
           (ApplyTT @x1 @x5))
          (HasType @x5 @x2))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_92100bd8153e4a7474471a6dfa836063 @x1 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_b57de78c44028e9a5d4c108d2844b896.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
  :named FStar.Classical_interpretation_Tm_arrow_b57de78c44028e9a5d4c108d2844b896))
(declare-fun Tm_refine_fb8fcd500526460d6c35204378b957ac (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fb8fcd500526460d6c35204378b957ac @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fb8fcd500526460d6c35204378b957ac @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fb8fcd500526460d6c35204378b957ac))
  :named refinement_kinding_Tm_refine_fb8fcd500526460d6c35204378b957ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fb8fcd500526460d6c35204378b957ac @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(92,4-92,45)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(92,4-92,45)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(92,4-92,45)
           (Valid
            ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(92,4-92,45)
            (ApplyTT (ApplyTT @x2 @x3) Tm_unit)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(92,4-92,45)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(92,4-92,45)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_fb8fcd500526460d6c35204378b957ac.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fb8fcd500526460d6c35204378b957ac @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fb8fcd500526460d6c35204378b957ac))
  :named refinement_interpretation_Tm_refine_fb8fcd500526460d6c35204378b957ac))
; haseq for Tm_refine_fb8fcd500526460d6c35204378b957ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,56-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fb8fcd500526460d6c35204378b957ac @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fb8fcd500526460d6c35204378b957ac @x0 @x1))))
    :qid haseqTm_refine_fb8fcd500526460d6c35204378b957ac))
  :named haseqTm_refine_fb8fcd500526460d6c35204378b957ac))
; _: squash (p x) -> Lemma (ensures q x ())
(declare-fun Tm_arrow_efcf6cff05349dc52b43f4e45003b81e (Term Term Term) Term)
; kinding_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
  :named kinding_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x2 @x3 @x4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
  :named FStar.Classical_pre_typing_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
; interpretation_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(92,4-92,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x1 @x2 @x3))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,68); use=FStar.Classical.fst(92,4-92,45)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Prims.squash (ApplyTT @x1 @x2)))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_fb8fcd500526460d6c35204378b957ac @x3 @x2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x1 @x2 @x3)))
    :qid FStar.Classical_interpretation_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
  :named FStar.Classical_interpretation_Tm_arrow_efcf6cff05349dc52b43f4e45003b81e))
(declare-fun Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(91,19-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c72d3788aa0ad3e610996d1e568c31e7))
  :named refinement_kinding_Tm_refine_c72d3788aa0ad3e610996d1e568c31e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(91,19-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(90,28-93,18)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(90,28-93,18)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Classical.fst(91,25-91,41); use=FStar.Classical.fst(90,28-93,18)
           (implies
            ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(90,28-93,18)
            (Valid
             ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(90,28-93,18)
             (ApplyTT @x2 @x3))
            ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(90,28-93,18)
            (Valid
             ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(90,28-93,18)
             (ApplyTT (ApplyTT @x4 @x3) Tm_unit))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(90,28-93,18)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(90,28-93,18)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_c72d3788aa0ad3e610996d1e568c31e7.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c72d3788aa0ad3e610996d1e568c31e7))
  :named refinement_interpretation_Tm_refine_c72d3788aa0ad3e610996d1e568c31e7))
; haseq for Tm_refine_c72d3788aa0ad3e610996d1e568c31e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(91,19-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x0 @x1 @x2))))
    :qid haseqTm_refine_c72d3788aa0ad3e610996d1e568c31e7))
  :named haseqTm_refine_c72d3788aa0ad3e610996d1e568c31e7))
; x: a -> Lemma (ensures p x ==> q x ())
(declare-fun Tm_arrow_eef036b91cc62878c46e8eb81669c879 (Term Term Term Universe) Term)
; kinding_Tm_arrow_eef036b91cc62878c46e8eb81669c879
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
  :named kinding_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
  :named FStar.Classical_pre_typing_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
; interpretation_Tm_arrow_eef036b91cc62878c46e8eb81669c879
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(90,17-91,41); use=FStar.Classical.fst(90,28-93,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fst(90,17-91,41); use=FStar.Classical.fst(90,28-93,18)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_c72d3788aa0ad3e610996d1e568c31e7 @x2 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_eef036b91cc62878c46e8eb81669c879.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
  :named FStar.Classical_interpretation_Tm_arrow_eef036b91cc62878c46e8eb81669c879))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (q: (_: a -> _: Prims.unit -> Prims.prop))
;   (f: (x: a -> FStar.Pervasives.Lemma (requires p x) (ensures q x ()))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (forall (x: a). p x ==> q x ()) ==> p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit). (p x ==> q x ()) ==> p pure_result) ==>
;           (forall (_: Prims.squash (p x)).
;               (* - Could not prove post-condition *)
;               forall (p: Prims.pure_post Prims.unit).
;                 (forall (pure_result: Prims.unit). q x () ==> p pure_result) ==>
;                 p x /\ (forall (pure_result: Prims.unit). q x () ==> p pure_result)) /\
;           (forall (any_result: (_: Prims.squash (p x) -> FStar.Pervasives.Lemma (ensures q x ())))
;               (pure_result: Prims.unit).
;               (p x ==> q x ()) ==> p pure_result)) /\
;     (forall (any_result: (x: a -> FStar.Pervasives.Lemma (ensures p x ==> q x ())))
;         (pure_result: Prims.unit).
;         (forall (x: a). p x ==> q x ()) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ghost_lemma’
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
       (HasType @x0 (Tm_type uu___85))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___85))
       (HasType @x2 (Tm_arrow_b2545b9f02ba33c26923aaa5aed89558 @x0 uu___85))
       (HasType @x3 (Tm_arrow_b57de78c44028e9a5d4c108d2844b896 @x1 @x0 @x2 uu___85)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(90,28-93,18)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Classical.fsti(293,12-293,43); use=FStar.Classical.fst(90,28-93,18)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 @x0)
                  ;; def=FStar.Classical.fsti(293,28-293,31); use=FStar.Classical.fst(90,28-93,18)
                  (Valid
                   ;; def=FStar.Classical.fsti(293,28-293,31); use=FStar.Classical.fst(90,28-93,18)
                   (ApplyTT @x1 @x6)))
                 ;; def=FStar.Classical.fsti(293,36-293,42); use=FStar.Classical.fst(90,28-93,18)
                 (or
                  label_2
                  ;; def=FStar.Classical.fsti(293,36-293,42); use=FStar.Classical.fst(90,28-93,18)
                  (Valid
                   ;; def=FStar.Classical.fsti(293,36-293,42); use=FStar.Classical.fst(90,28-93,18)
                   (ApplyTT (ApplyTT @x2 @x6) Tm_unit))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(90,28-93,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(90,28-93,18)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(90,28-93,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(90,28-93,18)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(90,28-93,18)
         (and
          ;; def=FStar.Classical.fst(90,28-93,18); use=FStar.Classical.fst(90,28-93,18)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 @x0)
             ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.fst(90,28-93,18)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(92,4-92,45)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x7 Prims.unit))
                     (implies
                      ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(92,4-92,45)
                      (Valid
                       ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(92,4-92,45)
                       (ApplyTT @x1 @x5))
                      ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(92,4-92,45)
                      (or
                       label_4
                       ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(92,4-92,45)
                       (Valid
                        ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(92,4-92,45)
                        (ApplyTT (ApplyTT @x2 @x5) Tm_unit)))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,45)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,45)
                     (ApplyTT @x6 @x7)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,45)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,45)
                      (ApplyTT @x6 @x7)))
                   :qid @query.6)))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(92,4-92,45)
                (and
                 ;; def=FStar.Classical.fst(92,4-92,45); use=FStar.Classical.fst(92,4-92,45)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Prims.squash (ApplyTT @x1 @x5)))
                    ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.fst(92,4-92,45)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(92,42-92,45)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (or label_5 (HasType @x9 Prims.unit))
                            ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(92,42-92,45)
                            (or
                             label_6
                             ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(92,42-92,45)
                             (Valid
                              ;; def=FStar.Classical.fsti(93,62-93,68); use=FStar.Classical.fst(92,42-92,45)
                              (ApplyTT (ApplyTT @x2 @x5) Tm_unit))))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                            (ApplyTT @x8 @x9)))
                          :pattern
                           (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                             (ApplyTT @x8 @x9)))
                          :qid @query.9)))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(92,42-92,45)
                       (and
                        ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(92,42-92,43)
                        (or
                         label_7
                         ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(92,42-92,43)
                         (Valid
                          ;; def=FStar.Classical.fsti(292,36-292,39); use=FStar.Classical.fst(92,42-92,43)
                          (ApplyTT @x1 @x5)))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(92,42-92,45)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Prims.unit)
                            ;; def=FStar.Classical.fsti(292,50-292,58); use=FStar.Classical.fst(92,42-92,43)
                            (Valid
                             ;; def=FStar.Classical.fsti(292,50-292,58); use=FStar.Classical.fst(92,42-92,43)
                             (ApplyTT (ApplyTT @x2 @x5) Tm_unit)))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,42-92,45)
                            (ApplyTT @x8 @x9)))
                          :qid @query.10))))
                      :qid @query.8)))
                   :qid @query.7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(92,4-92,45)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Tm_arrow_efcf6cff05349dc52b43f4e45003b81e @x1 @x5 @x2))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(92,4-92,18)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.unit)
                        ;; def=FStar.Classical.fsti(94,12-94,24); use=FStar.Classical.fst(92,4-92,18)
                        (implies
                         ;; def=FStar.Classical.fst(92,20-92,25); use=FStar.Classical.fst(92,4-92,18)
                         (Valid
                          ;; def=FStar.Classical.fst(92,20-92,25); use=FStar.Classical.fst(92,4-92,18)
                          (ApplyTT @x1 @x5))
                         ;; def=FStar.Classical.fsti(94,19-94,23); use=FStar.Classical.fst(92,4-92,18)
                         (Valid
                          ;; def=FStar.Classical.fsti(94,19-94,23); use=FStar.Classical.fst(92,4-92,18)
                          (ApplyTT (ApplyTT @x2 @x5) Tm_unit))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,18)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(92,4-92,18)
                        (ApplyTT @x6 @x8)))
                      :qid @query.12)))
                   :qid @query.11))))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(90,28-93,18)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_eef036b91cc62878c46e8eb81669c879 @x0 @x1 @x2 uu___85))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(93,2-93,14)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(93,2-93,14)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 @x0)
                     ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(93,2-93,14)
                     (Valid
                      ;; def=FStar.Classical.fst(91,26-91,29); use=FStar.Classical.fst(93,2-93,14)
                      (ApplyTT @x1 @x7)))
                    ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(93,2-93,14)
                    (Valid
                     ;; def=FStar.Classical.fst(91,34-91,40); use=FStar.Classical.fst(93,2-93,14)
                     (ApplyTT (ApplyTT @x2 @x7) Tm_unit)))
                   :qid @query.15)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(93,2-93,14)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(93,2-93,14)
                 (ApplyTT @x4 @x6)))
               :qid @query.14)))
            :qid @query.13))))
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

; QUERY ID: (FStar.Classical.ghost_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___42 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (p: (_: a -> Prims.prop)) (witness: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     p witness /\ (forall (pure_result: Prims.unit). (exists (x: a). p x) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_intro’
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
       (HasType @x0 (Tm_type uu___42))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___42))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Classical.fsti(311,22-311,33); use=FStar.Classical.fst(96,32-96,34)
          (Valid
           ;; def=FStar.Classical.fsti(311,22-311,33); use=FStar.Classical.fst(96,32-96,34)
           (ApplyTT @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(96,32-96,34)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Classical.fst(96,32-96,34)
              (or
               label_2
               ;; def=FStar.Classical.fsti(311,44-311,64); use=FStar.Classical.fst(96,32-96,34)
               (exists ((@x5 Term))
                (! (and
                  (HasType @x5 @x0)
                  ;; def=FStar.Classical.fsti(311,60-311,63); use=FStar.Classical.fst(96,32-96,34)
                  (Valid
                   ;; def=FStar.Classical.fsti(311,60-311,63); use=FStar.Classical.fst(96,32-96,34)
                   (ApplyTT @x1 @x5)))
                 :qid @query.3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(96,32-96,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(96,32-96,34)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(96,32-96,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(96,32-96,34)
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

; QUERY ID: (FStar.Classical.exists_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fsti(626,26-626,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
(push) ;; push{1
; universe local constant
(declare-fun uu___81 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_95e7d5747719889dc8fd06335bd10066 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(99,42-99,56); use=FStar.Classical.fst(99,42-99,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_95e7d5747719889dc8fd06335bd10066))
  :named refinement_kinding_Tm_refine_95e7d5747719889dc8fd06335bd10066))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(99,42-99,56); use=FStar.Classical.fst(99,42-99,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(99,42-99,56)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(99,42-99,47)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Classical.fst(99,48-99,56); use=FStar.Classical.fst(99,42-99,47)
           (not
            ;; def=FStar.Classical.fst(99,50-99,55); use=FStar.Classical.fst(99,42-99,47)
            (Valid
             ;; def=FStar.Classical.fst(99,50-99,55); use=FStar.Classical.fst(99,42-99,47)
             (ApplyTT @x2 @x3))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(99,42-99,56)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(99,42-99,56)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_95e7d5747719889dc8fd06335bd10066.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_95e7d5747719889dc8fd06335bd10066))
  :named refinement_interpretation_Tm_refine_95e7d5747719889dc8fd06335bd10066))
; haseq for Tm_refine_95e7d5747719889dc8fd06335bd10066
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(99,42-99,56); use=FStar.Classical.fst(99,42-99,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x0 @x1))))
    :qid haseqTm_refine_95e7d5747719889dc8fd06335bd10066))
  :named haseqTm_refine_95e7d5747719889dc8fd06335bd10066))
; x: a -> Lemma (ensures ~(p x))
(declare-fun Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 (Term Term Universe) Term)
; kinding_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,56); use=FStar.Classical.fst(99,37-99,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))
  :named kinding_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,56); use=FStar.Classical.fst(99,37-99,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x2 @x3 @u4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))
  :named FStar.Classical_pre_typing_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))
; interpretation_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,56); use=FStar.Classical.fst(99,37-99,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fst(98,31-99,56); use=FStar.Classical.fst(99,37-99,56)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_95e7d5747719889dc8fd06335bd10066 @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))
  :named FStar.Classical_interpretation_Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7))

; _: (x: a -> Lemma (ensures ~(p x))) -> Lemma (ensures l_False)
(declare-fun Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 (Term Term Universe) Term)
; kinding_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,72); use=FStar.Classical.fst(99,37-99,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
  :named kinding_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,72); use=FStar.Classical.fst(99,37-99,72)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x2 @x3 @u4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
  :named FStar.Classical_pre_typing_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
; interpretation_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(98,31-99,72); use=FStar.Classical.fst(99,37-99,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x1 @x2 @u3))
     (and
      ;; def=FStar.Classical.fst(98,31-99,72); use=FStar.Classical.fst(99,37-99,72)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_arrow_e1ef5e3ac8ba0afa2cb5cde5c31c83f7 @x1 @x2 @u3))
         (HasType (ApplyTT @x0 @x4) Tm_refine_f1ecc6ab6882a651504f328937700647))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x1 @x2 @u3)))
    :qid FStar.Classical_interpretation_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
  :named FStar.Classical_interpretation_Tm_arrow_2b3d8319b92f72bd53363b91c0708e57))
(declare-fun Tm_refine_d7f74bc5f26d907458dc4f897946b118 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(101,17-101,35); use=FStar.Classical.fst(101,2-101,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d7f74bc5f26d907458dc4f897946b118))
  :named refinement_kinding_Tm_refine_d7f74bc5f26d907458dc4f897946b118))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(101,17-101,35); use=FStar.Classical.fst(101,2-101,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fst(101,17-101,35); use=FStar.Classical.fst(101,2-101,15)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.Classical.fst(101,28-101,34); use=FStar.Classical.fst(101,2-101,15)
         (not
          ;; def=FStar.Classical.fst(101,29-101,34); use=FStar.Classical.fst(101,2-101,15)
          (Valid
           ;; def=FStar.Classical.fst(101,29-101,34); use=FStar.Classical.fst(101,2-101,15)
           (ApplyTT @x4 @x5))))
        :qid refinement_interpretation_Tm_refine_d7f74bc5f26d907458dc4f897946b118.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d7f74bc5f26d907458dc4f897946b118))
  :named refinement_interpretation_Tm_refine_d7f74bc5f26d907458dc4f897946b118))
; haseq for Tm_refine_d7f74bc5f26d907458dc4f897946b118
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(101,17-101,35); use=FStar.Classical.fst(101,2-101,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u0 @x1 @x2))))
    :qid haseqTm_refine_d7f74bc5f26d907458dc4f897946b118))
  :named haseqTm_refine_d7f74bc5f26d907458dc4f897946b118))


; _: squash (forall (x: a). ~(p x)) -> squash l_False
(declare-fun Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da (Universe Term Term) Term)
; kinding_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
  :named kinding_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u2 @x3 @x4)))
    :qid FStar.Classical_pre_typing_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
  :named FStar.Classical_pre_typing_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
; interpretation_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u1 @x2 @x3))
     (and
      ;; def=FStar.Classical.fsti(32,20-32,24); use=FStar.Classical.fst(101,2-101,67)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_d7f74bc5f26d907458dc4f897946b118 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Tm_refine_f1ecc6ab6882a651504f328937700647))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Classical_interpretation_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da @u1 @x2 @x3)))
    :qid FStar.Classical_interpretation_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
  :named FStar.Classical_interpretation_Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da))
(declare-fun Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ac2d2aa01a613c41ff6f621a843949d9))
  :named refinement_kinding_Tm_refine_ac2d2aa01a613c41ff6f621a843949d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(101,2-101,67)
      (implies
       ;; def=FStar.Classical.fst(101,17-101,35); use=FStar.Classical.fst(101,2-101,67)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x3)
          ;; def=FStar.Classical.fst(101,28-101,34); use=FStar.Classical.fst(101,2-101,67)
          (not
           ;; def=FStar.Classical.fst(101,29-101,34); use=FStar.Classical.fst(101,2-101,67)
           (Valid
            ;; def=FStar.Classical.fst(101,29-101,34); use=FStar.Classical.fst(101,2-101,67)
            (ApplyTT @x4 @x5))))
         :qid refinement_interpretation_Tm_refine_ac2d2aa01a613c41ff6f621a843949d9.1))
       ;; def=FStar.Classical.fst(101,37-101,42); use=FStar.Classical.fst(101,2-101,67)
       false)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ac2d2aa01a613c41ff6f621a843949d9))
  :named refinement_interpretation_Tm_refine_ac2d2aa01a613c41ff6f621a843949d9))
; haseq for Tm_refine_ac2d2aa01a613c41ff6f621a843949d9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Classical.fst(101,2-101,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 @u0 @x1 @x2))))
    :qid haseqTm_refine_ac2d2aa01a613c41ff6f621a843949d9))
  :named haseqTm_refine_ac2d2aa01a613c41ff6f621a843949d9))

; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (f:
;   (_: (x: a -> FStar.Pervasives.Lemma (ensures ~(p x)))
;       -> FStar.Pervasives.Lemma (ensures Prims.l_False))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (exists (x: a). p x) ==> p pure_result) ==>
;     (forall (_: Prims.squash (forall (x: a). ~(p x))).
;         (* - Could not prove post-condition *)
;         forall (x: a).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit). ~(p x) ==> p pure_result) ==>
;             (forall (any_result: Prims.unit). p any_result)) /\
;     (forall (any_result: (_: Prims.squash (forall (x: a). ~(p x)) -> Prims.squash Prims.l_False))
;         (any_result: Prims.squash ((forall (x: a). ~(p x)) ==> Prims.l_False))
;         (any_result: Prims.squash ((forall (x: a). ~(p x)) ==> Prims.l_False)).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exists_intro_not_all_not’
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
       (HasType @x0 (Tm_type uu___81))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___81))
       (HasType @x2 (Tm_arrow_2b3d8319b92f72bd53363b91c0708e57 @x0 @x1 uu___81)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(101,2-101,67)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Classical.fst(100,12-100,27); use=FStar.Classical.fst(101,2-101,67)
              (or
               label_2
               ;; def=FStar.Classical.fst(100,12-100,27); use=FStar.Classical.fst(101,2-101,67)
               (exists ((@x5 Term))
                (! (and
                  (HasType @x5 @x0)
                  ;; def=FStar.Classical.fst(100,23-100,26); use=FStar.Classical.fst(101,2-101,67)
                  (Valid
                   ;; def=FStar.Classical.fst(100,23-100,26); use=FStar.Classical.fst(101,2-101,67)
                   (ApplyTT @x1 @x5)))
                 :qid @query.3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,2-101,67)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,2-101,67)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,2-101,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,2-101,67)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(101,2-101,67)
         (and
          ;; def=FStar.Classical.fst(101,2-101,67); use=FStar.Classical.fst(101,2-101,67)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_d7f74bc5f26d907458dc4f897946b118 uu___81 @x0 @x1))
             ;; def=FStar.Classical.fst(101,53-101,66); use=FStar.Classical.fst(101,53-101,66)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 @x0)
                ;; def=Prims.fst(373,4-373,44); use=FStar.Classical.fst(101,53-101,66)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(101,64-101,66)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (or label_3 (HasType @x7 Prims.unit))
                        ;; def=FStar.Classical.fst(99,48-99,56); use=FStar.Classical.fst(101,64-101,66)
                        (or
                         label_4
                         ;; def=FStar.Classical.fst(99,48-99,56); use=FStar.Classical.fst(101,64-101,66)
                         (not
                          ;; def=FStar.Classical.fst(99,50-99,55); use=FStar.Classical.fst(101,64-101,66)
                          (Valid
                           ;; def=FStar.Classical.fst(99,50-99,55); use=FStar.Classical.fst(101,64-101,66)
                           (ApplyTT @x1 @x5)))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,64-101,66)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,64-101,66)
                        (ApplyTT @x6 @x7)))
                      :pattern
                       (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,64-101,66)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(101,64-101,66)
                         (ApplyTT @x6 @x7)))
                      :qid @query.7)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(101,53-101,66)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 Prims.unit)
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(101,53-101,66)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(101,53-101,66)
                       (ApplyTT @x6 @x7)))
                     :qid @query.8)))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(101,2-101,67)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_d1cd7f94d58d425fd8d7cd09111686da uu___81 @x0 @x1))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(101,2-101,67)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 uu___81 @x0 @x1))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(101,2-101,67)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 (Tm_refine_ac2d2aa01a613c41ff6f621a843949d9 uu___81 @x0 @x1))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(101,2-101,67)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(101,2-101,67)
                    (ApplyTT @x3 @x6)))
                  :qid @query.11)))
               :qid @query.10)))
            :qid @query.9))))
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

; QUERY ID: (FStar.Classical.exists_intro_not_all_not, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_d87ccf0a974c43c4417b62c933d3527d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(322,75-322,92); use=FStar.Classical.fst(103,4-103,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d87ccf0a974c43c4417b62c933d3527d))
  :named refinement_kinding_Tm_refine_d87ccf0a974c43c4417b62c933d3527d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(322,75-322,92); use=FStar.Classical.fst(103,4-103,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(103,4-103,20)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(103,4-103,20)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Classical.fsti(322,81-322,92); use=FStar.Classical.fst(103,4-103,20)
           (implies
            ;; def=FStar.Classical.fsti(322,82-322,85); use=FStar.Classical.fst(103,4-103,20)
            (Valid
             ;; def=FStar.Classical.fsti(322,82-322,85); use=FStar.Classical.fst(103,4-103,20)
             (ApplyTT @x2 @x3))
            ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
            (Valid
             ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
             @x4)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(103,4-103,20)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(103,4-103,20)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_d87ccf0a974c43c4417b62c933d3527d.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d87ccf0a974c43c4417b62c933d3527d))
  :named refinement_interpretation_Tm_refine_d87ccf0a974c43c4417b62c933d3527d))
; haseq for Tm_refine_d87ccf0a974c43c4417b62c933d3527d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(322,75-322,92); use=FStar.Classical.fst(103,4-103,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x0 @x1 @x2))))
    :qid haseqTm_refine_d87ccf0a974c43c4417b62c933d3527d))
  :named haseqTm_refine_d87ccf0a974c43c4417b62c933d3527d))
; x: a -> Lemma (ensures p x ==> r)
(declare-fun Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 (Term Term Term Universe) Term)
; kinding_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(103,22-103,23); use=FStar.Classical.fst(103,4-103,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
  :named kinding_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(103,22-103,23); use=FStar.Classical.fst(103,4-103,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x2 @x3 @x4 @u5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
  :named FStar.Classical_pre_typing_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
; interpretation_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(103,22-103,23); use=FStar.Classical.fst(103,4-103,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Classical.fst(103,22-103,23); use=FStar.Classical.fst(103,4-103,23)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_d87ccf0a974c43c4417b62c933d3527d @x2 @x5 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x1 @x2 @x3 @u4)))
    :qid FStar.Classical_interpretation_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
  :named FStar.Classical_interpretation_Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (r: Prims.prop)
;   (f: (x: a -> FStar.Pervasives.Lemma (ensures p x ==> r))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). ((exists (x: a). p x) ==> r) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit). (forall (x: a). p x ==> r) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_to_exists’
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
       (HasType @x0 (Tm_type uu___72))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___72))
       (HasType @x2 Prims.prop)
       (HasType @x3 (Tm_arrow_2ddcfe3a3e9920dde2a34ab4cd92f893 @x0 @x1 @x2 uu___72)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(103,34-103,48)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              (implies
               ;; def=FStar.Classical.fsti(323,13-323,33); use=FStar.Classical.fst(103,34-103,48)
               (exists ((@x6 Term))
                (! (and
                  (HasType @x6 @x0)
                  ;; def=FStar.Classical.fsti(323,29-323,32); use=FStar.Classical.fst(103,34-103,48)
                  (Valid
                   ;; def=FStar.Classical.fsti(323,29-323,32); use=FStar.Classical.fst(103,34-103,48)
                   (ApplyTT @x1 @x6)))
                 :qid @query.3))
               ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
               (or
                label_2
                ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
                (Valid
                 ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
                 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(103,34-103,48)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Classical.fst(103,34-103,46)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 @x0)
                 ;; def=FStar.Classical.fsti(322,82-322,85); use=FStar.Classical.fst(103,34-103,46)
                 (Valid
                  ;; def=FStar.Classical.fsti(322,82-322,85); use=FStar.Classical.fst(103,34-103,46)
                  (ApplyTT @x1 @x6)))
                ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
                (Valid
                 ;; def=FStar.Classical.fst(103,28-103,29); use=FStar.Classical.fst(103,28-103,29)
                 @x2))
               :qid @query.5)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(103,34-103,48)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Classical.forall_to_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___105 () Universe)
; universe local constant
(declare-fun uu___106 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(335,28-335,54); use=FStar.Classical.fst(105,4-105,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
  :named refinement_kinding_Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(335,28-335,54); use=FStar.Classical.fst(105,4-105,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(105,4-105,22)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(105,4-105,22)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Classical.fsti(335,34-335,54); use=FStar.Classical.fst(105,4-105,22)
           (implies
            ;; def=FStar.Classical.fsti(335,35-335,47); use=FStar.Classical.fst(105,4-105,22)
            (and
             ;; def=FStar.Classical.fsti(335,36-335,39); use=FStar.Classical.fst(105,4-105,22)
             (Valid
              ;; def=FStar.Classical.fsti(335,36-335,39); use=FStar.Classical.fst(105,4-105,22)
              (ApplyTT @x2 @x3))
             ;; def=FStar.Classical.fsti(335,43-335,46); use=FStar.Classical.fst(105,4-105,22)
             (Valid
              ;; def=FStar.Classical.fsti(335,43-335,46); use=FStar.Classical.fst(105,4-105,22)
              (ApplyTT @x4 @x5)))
            ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
            (Valid
             ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(105,4-105,22)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(105,4-105,22)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
  :named refinement_interpretation_Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
; haseq for Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(335,28-335,54); use=FStar.Classical.fst(105,4-105,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
  :named haseqTm_refine_0e1a3d69d66ea4219404bfef3aae75a8))
; x: a -> y: b -> Lemma (ensures p x /\ q y ==> r)
(declare-fun
 Tm_arrow_af1140b93051778a56b3f134a2873c64
 (Term Term Term Term Term Universe Universe)
 Term)
; kinding_Tm_arrow_af1140b93051778a56b3f134a2873c64
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(105,24-105,31); use=FStar.Classical.fst(105,4-105,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (HasType
     (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x0 @x1 @x2 @x3 @x4 @u5 @u6)
     (Tm_type (U_max @u5 @u6)))
    :pattern
     ((HasType
       (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x0 @x1 @x2 @x3 @x4 @u5 @u6)
       (Tm_type (U_max @u5 @u6))))
    :qid kinding_Tm_arrow_af1140b93051778a56b3f134a2873c64))
  :named kinding_Tm_arrow_af1140b93051778a56b3f134a2873c64))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(105,24-105,31); use=FStar.Classical.fst(105,4-105,31)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x2 @x3 @x4 @x5 @x6 @u7 @u8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x2 @x3 @x4 @x5 @x6 @u7 @u8)))
    :qid FStar.Classical_pre_typing_Tm_arrow_af1140b93051778a56b3f134a2873c64))
  :named FStar.Classical_pre_typing_Tm_arrow_af1140b93051778a56b3f134a2873c64))
; interpretation_Tm_arrow_af1140b93051778a56b3f134a2873c64
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(105,24-105,31); use=FStar.Classical.fst(105,4-105,31)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe) (@u7 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x1 @x2 @x3 @x4 @x5 @u6 @u7))
     (and
      ;; def=FStar.Classical.fst(105,24-105,31); use=FStar.Classical.fst(105,4-105,31)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 @x1) (HasType @x9 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x8) @x9)
          (Tm_refine_0e1a3d69d66ea4219404bfef3aae75a8 @x3 @x8 @x4 @x9 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.Classical_interpretation_Tm_arrow_af1140b93051778a56b3f134a2873c64.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.fst(105,24-105,31); use=FStar.Classical.fst(105,4-105,31)
      (forall ((@x8 Term))
       (! (implies (HasType @x8 @x1) (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.Classical_interpretation_Tm_arrow_af1140b93051778a56b3f134a2873c64.2))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x1 @x2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.Classical_interpretation_Tm_arrow_af1140b93051778a56b3f134a2873c64))
  :named FStar.Classical_interpretation_Tm_arrow_af1140b93051778a56b3f134a2873c64))
; Encoding query formula : forall (a: Type)
;   (p: (_: a -> Prims.prop))
;   (b: Type)
;   (q: (_: b -> Prims.prop))
;   (r: Prims.prop)
;   (f: (x: a -> y: b -> FStar.Pervasives.Lemma (ensures p x /\ q y ==> r))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         ((exists (x: a). p x) /\ (exists (y: b). q y) ==> r) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit). (forall (x: a) (y: b). p x /\ q y ==> r) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let forall_to_exists_2’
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
       (HasType @x0 (Tm_type uu___105))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___105))
       (HasType @x2 (Tm_type uu___106))
       (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 uu___106))
       (HasType @x4 Prims.prop)
       (HasType
        @x5
        (Tm_arrow_af1140b93051778a56b3f134a2873c64 @x0 @x2 @x1 @x3 @x4 uu___105 uu___106)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(105,42-105,58)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              (implies
               ;; def=FStar.Classical.fsti(336,13-336,59); use=FStar.Classical.fst(105,42-105,58)
               (and
                ;; def=FStar.Classical.fsti(336,14-336,34); use=FStar.Classical.fst(105,42-105,58)
                (exists ((@x8 Term))
                 (! (and
                   (HasType @x8 @x0)
                   ;; def=FStar.Classical.fsti(336,30-336,33); use=FStar.Classical.fst(105,42-105,58)
                   (Valid
                    ;; def=FStar.Classical.fsti(336,30-336,33); use=FStar.Classical.fst(105,42-105,58)
                    (ApplyTT @x1 @x8)))
                  :qid @query.3))
                ;; def=FStar.Classical.fsti(336,38-336,58); use=FStar.Classical.fst(105,42-105,58)
                (exists ((@x8 Term))
                 (! (and
                   (HasType @x8 @x2)
                   ;; def=FStar.Classical.fsti(336,54-336,57); use=FStar.Classical.fst(105,42-105,58)
                   (Valid
                    ;; def=FStar.Classical.fsti(336,54-336,57); use=FStar.Classical.fst(105,42-105,58)
                    (ApplyTT @x3 @x8)))
                  :qid @query.4)))
               ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
               (or
                label_2
                ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
                (Valid
                 ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
                 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(105,42-105,58)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.unit)
             ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Classical.fst(105,42-105,56)
             (forall ((@x8 Term) (@x9 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 (HasType @x9 @x2)
                 ;; def=FStar.Classical.fsti(335,36-335,39); use=FStar.Classical.fst(105,42-105,56)
                 (Valid
                  ;; def=FStar.Classical.fsti(335,36-335,39); use=FStar.Classical.fst(105,42-105,56)
                  (ApplyTT @x1 @x8))
                 ;; def=FStar.Classical.fsti(335,43-335,46); use=FStar.Classical.fst(105,42-105,56)
                 (Valid
                  ;; def=FStar.Classical.fsti(335,43-335,46); use=FStar.Classical.fst(105,42-105,56)
                  (ApplyTT @x3 @x9)))
                ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
                (Valid
                 ;; def=FStar.Classical.fst(105,36-105,37); use=FStar.Classical.fst(105,36-105,37)
                 @x4))
               :qid @query.6)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(105,42-105,58)
             (ApplyTT @x6 @x7)))
           :qid @query.5)))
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

; QUERY ID: (FStar.Classical.forall_to_exists_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___56 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b46e74b04b958b2e2220a0876a9d032a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(344,10-344,30); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_kinding_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(344,10-344,30); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(344,10-344,30); use=FStar.Classical.fst(107,4-107,15)
      (exists ((@x5 Term))
       (! (and
         (HasType @x5 @x3)
         ;; def=FStar.Classical.fsti(344,26-344,29); use=FStar.Classical.fst(107,4-107,15)
         (Valid
          ;; def=FStar.Classical.fsti(344,26-344,29); use=FStar.Classical.fst(107,4-107,15)
          (ApplyTT @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named refinement_interpretation_Tm_refine_b46e74b04b958b2e2220a0876a9d032a))
; haseq for Tm_refine_b46e74b04b958b2e2220a0876a9d032a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(344,10-344,30); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b46e74b04b958b2e2220a0876a9d032a @u0 @x1 @x2))))
    :qid haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))
  :named haseqTm_refine_b46e74b04b958b2e2220a0876a9d032a))

; x: a{p x} -> Prims.GTot (squash goal)
(declare-fun Tm_arrow_af2dd2362ab0719a5554341da81e1e8b (Universe Term Term Term) Term)
; kinding_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))
  :named kinding_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u2 @x3 @x4 @x5)))
    :qid FStar.Classical_pre_typing_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))
  :named FStar.Classical_pre_typing_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))
; interpretation_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Classical.fst(107,4-107,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Classical.fsti(342,7-345,20); use=FStar.Classical.fst(107,4-107,15)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_1817f777d5994383ef13cd5575240364 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x5) (Prims.squash @x4)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Classical_interpretation_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b @u1 @x2 @x3 @x4)))
    :qid FStar.Classical_interpretation_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))
  :named FStar.Classical_interpretation_Tm_arrow_af2dd2362ab0719a5554341da81e1e8b))


; Encoding query formula : forall (goal: Prims.prop)
;   (a: Type)
;   (p: (_: a -> Prims.prop))
;   (have: Prims.squash (exists (x: a). p x))
;   (f: (x: a{p x} -> Prims.GTot (Prims.squash goal))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). goal ==> p pure_result) ==>
;     (exists (x: a). p x) /\
;     (forall (any_result: (_: a -> Prims.prop)).
;         p == any_result ==>
;         (forall (any_result: x: a{p x}).
;             Prims.indefinite_description p == any_result ==>
;             (forall (any_result: Prims.squash goal) (any_result: Prims.squash goal). p any_result)))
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
       (HasType @x0 Prims.prop)
       (HasType @x1 (Tm_type uu___56))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___56))
       (HasType @x3 (Tm_refine_b46e74b04b958b2e2220a0876a9d032a uu___56 @x1 @x2))
       (HasType @x4 (Tm_arrow_af2dd2362ab0719a5554341da81e1e8b uu___56 @x2 @x1 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(108,2-108,30)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Classical.fst(107,16-107,20); use=FStar.Classical.fst(107,16-107,20)
              (or
               label_2
               ;; def=FStar.Classical.fst(107,16-107,20); use=FStar.Classical.fst(107,16-107,20)
               (Valid
                ;; def=FStar.Classical.fst(107,16-107,20); use=FStar.Classical.fst(107,16-107,20)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(108,2-108,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(108,2-108,30)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(108,2-108,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(108,2-108,30)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(108,2-108,30)
         (and
          ;; def=Prims.fst(632,63-632,76); use=FStar.Classical.fst(108,28-108,29)
          (or
           label_3
           ;; def=Prims.fst(632,63-632,76); use=FStar.Classical.fst(108,28-108,29)
           (exists ((@x6 Term))
            (! (and
              (HasType @x6 @x1)
              ;; def=Prims.fst(632,73-632,76); use=FStar.Classical.fst(108,28-108,29)
              (Valid
               ;; def=Prims.fst(632,73-632,76); use=FStar.Classical.fst(108,28-108,29)
               (ApplyTT @x2 @x6)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(108,2-108,30)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___56))
              ;; def=Prims.fst(632,46-632,47); use=FStar.Classical.fst(108,2-108,30)
              (= @x2 @x6))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(108,2-108,30)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___56 @x2 @x1))
                 ;; def=FStar.Classical.fsti(345,11-345,12); use=FStar.Classical.fst(108,2-108,30)
                 (= (Prims.indefinite_description uu___56 @x1 @x2) @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(108,2-108,30)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (Prims.squash @x0))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(108,2-108,30)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 (Prims.squash @x0))
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(108,2-108,30)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Classical.fst(108,2-108,30)
                       (ApplyTT @x5 @x9)))
                     :qid @query.7)))
                  :qid @query.6)))
               :qid @query.5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.exists_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(355,15-355,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(355,15-355,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(355,15-355,23)
      (or
       ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
       (Valid
        ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
        @x2)
       ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
       (Valid
        ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; haseq for Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(355,15-355,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))))
    :qid haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; _: squash (l \/ r) -> prop
(declare-fun Tm_arrow_3ac69b6484416c12a2cd6805175a05ce (Term Term) Term)
; kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fsti(355,15-355,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fsti(355,15-355,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fsti(355,15-355,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fsti(355,15-355,31)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fsti(356,17-356,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(declare-fun Tm_refine_d60058614d6d8dd54590aca21c01d92c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fsti(356,17-356,32)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fsti(356,17-356,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fsti(356,17-356,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fsti(356,17-356,22)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fsti(356,17-356,22)
           (Valid
            ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fsti(356,17-356,22)
            (ApplyTT @x2 Tm_unit)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fsti(356,17-356,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fsti(356,17-356,32)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
    :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; haseq for Tm_refine_d60058614d6d8dd54590aca21c01d92c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fsti(356,17-356,32)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0))))
    :qid haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
; _: squash l -> Lemma (ensures goal ())
(declare-fun Tm_arrow_07794d156b4d35133a80018e1577c78d (Term Term) Term)
; kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fsti(356,12-356,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fsti(356,12-356,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fsti(356,12-356,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fsti(356,12-356,32)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))

; Encoding query formula : forall (l: Prims.prop) (r: Prims.prop) (goal: (_: Prims.squash (l \/ r) -> Prims.prop)).
;   (forall (_: Prims.squash l) (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) l \/ r) /\
;   (forall (hl: (_: Prims.squash l -> FStar.Pervasives.Lemma (ensures goal ()))).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (_: Prims.squash r) (_: Prims.squash Prims.l_True).
;         (* - Could not prove post-condition *) l \/ r)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Classical.or_elim’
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
   ;; def=FStar.Classical.fsti(353,0-358,34); use=FStar.Classical.fsti(353,0-358,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1)))
      ;; def=FStar.Classical.fsti(353,0-358,34); use=FStar.Classical.fsti(353,0-358,34)
      (and
       ;; def=FStar.Classical.fsti(354,14-358,34); use=FStar.Classical.fsti(354,14-358,34)
       (forall ((@x3 Term) (@x4 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.squash @x0))
           (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
          ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(356,29-356,31)
          (or
           label_1
           ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
           (Valid
            ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
            @x0)
           ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
           (Valid
            ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
            @x1)))
         :qid @query.1))
       ;; def=FStar.Classical.fsti(353,0-358,34); use=FStar.Classical.fsti(353,0-358,34)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x2))
          ;; def=FStar.Classical.fsti(354,14-358,34); use=FStar.Classical.fsti(354,14-358,34)
          (forall ((@x4 Term) (@x5 Term))
           (! (implies
             (and
              (HasType @x4 (Prims.squash @x1))
              (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
             ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fsti(357,29-357,31)
             (or
              label_2
              ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
              (Valid
               ;; def=FStar.Classical.fsti(354,8-354,9); use=FStar.Classical.fsti(355,16-355,17)
               @x0)
              ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
              (Valid
               ;; def=FStar.Classical.fsti(354,11-354,12); use=FStar.Classical.fsti(355,21-355,22)
               @x1)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.or_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
      (or
       ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
       (Valid
        ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
        @x2)
       ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
       (Valid
        ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; haseq for Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))))
    :qid haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; _: squash (l \/ r) -> prop
(declare-fun Tm_arrow_3ac69b6484416c12a2cd6805175a05ce (Term Term) Term)
; kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
(declare-fun Tm_refine_d60058614d6d8dd54590aca21c01d92c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(111,4-111,11)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(111,4-111,11)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fst(111,4-111,11)
           (Valid
            ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fst(111,4-111,11)
            (ApplyTT @x2 Tm_unit)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(111,4-111,11)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(111,4-111,11)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
    :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; haseq for Tm_refine_d60058614d6d8dd54590aca21c01d92c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0))))
    :qid haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
; _: squash l -> Lemma (ensures goal ())
(declare-fun Tm_arrow_07794d156b4d35133a80018e1577c78d (Term Term) Term)
; kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))


; _: squash l -> prop
(declare-fun Tm_arrow_6f46a0804db9776e173903b651a856c3 (Term) Term)
; kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(112,2-113,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named kinding_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(112,2-113,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x2)))
    :qid FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_pre_typing_Tm_arrow_6f46a0804db9776e173903b651a856c3))
; interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(112,2-113,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
     (and
      ;; def=FStar.Classical.fsti(93,21-93,44); use=FStar.Classical.fst(112,2-113,42)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Prims.squash @x1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1)))
    :qid FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))
  :named FStar.Classical_interpretation_Tm_arrow_6f46a0804db9776e173903b651a856c3))


(declare-fun Tm_abs_df3c6f5db9b86f2741804599abeac5cc (Term Term) Term)
; typing_Tm_abs_df3c6f5db9b86f2741804599abeac5cc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(113,31-113,38); use=FStar.Classical.fst(113,31-113,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x0 @x1)
     (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
    :pattern ((Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x0 @x1))
    :qid typing_Tm_abs_df3c6f5db9b86f2741804599abeac5cc))
  :named typing_Tm_abs_df3c6f5db9b86f2741804599abeac5cc))
; interpretation_Tm_abs_df3c6f5db9b86f2741804599abeac5cc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fst(113,31-113,38); use=FStar.Classical.fst(113,31-113,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x1 @x2) @x0) (ApplyTT @x2 Tm_unit))
    :pattern ((ApplyTT (Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x1 @x2) @x0))
    :qid interpretation_Tm_abs_df3c6f5db9b86f2741804599abeac5cc))
  :named interpretation_Tm_abs_df3c6f5db9b86f2741804599abeac5cc))


; Encoding query formula : forall (l: Prims.prop)
;   (r: Prims.prop)
;   (goal: (_: Prims.squash (l \/ r) -> Prims.prop))
;   (hl: (_: Prims.squash l -> FStar.Pervasives.Lemma (ensures goal ())))
;   (hr: (_: Prims.squash r -> FStar.Pervasives.Lemma (ensures goal ()))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). (l \/ r ==> goal ()) ==> p pure_result) ==>
;     (forall (_: Prims.squash l). (* - Could not prove post-condition *) l \/ r) /\
;     (forall (any_result: (_: Prims.squash l -> Prims.prop)).
;         (fun _ -> goal ()) == any_result ==>
;         (forall (pure_result: Prims.unit).
;             (l ==> goal ()) ==>
;             (forall (_: Prims.squash r). (* - Could not prove post-condition *) l \/ r) /\
;             (forall (any_result: (_: Prims.squash r -> Prims.prop)).
;                 (fun _ -> goal ()) == any_result ==>
;                 (forall (pure_result: Prims.unit). (r ==> goal ()) ==> p pure_result))))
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1))
       (HasType @x3 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x2))
       (HasType @x4 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(112,2-113,42)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              (implies
               ;; def=FStar.Classical.fsti(358,13-358,21); use=FStar.Classical.fst(112,2-113,42)
               (or
                ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
                (Valid
                 ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
                 @x0)
                ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
                (Valid
                 ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
                 @x1))
               ;; def=FStar.Classical.fsti(358,26-358,33); use=FStar.Classical.fst(112,2-113,42)
               (or
                label_2
                ;; def=FStar.Classical.fsti(358,26-358,33); use=FStar.Classical.fst(112,2-113,42)
                (Valid
                 ;; def=FStar.Classical.fsti(358,26-358,33); use=FStar.Classical.fst(112,2-113,42)
                 (ApplyTT @x2 Tm_unit)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(112,2-113,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(112,2-113,42)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(112,2-113,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(112,2-113,42)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(112,2-113,42)
         (and
          ;; def=FStar.Classical.fst(112,2-113,42); use=FStar.Classical.fst(112,2-113,42)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Prims.squash @x0))
             ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(112,36-112,38)
             (or
              label_3
              ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
              (Valid
               ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
               @x0)
              ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
              (Valid
               ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
               @x1)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(112,2-113,42)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x0))
              ;; def=FStar.Classical.fsti(93,32-93,33); use=FStar.Classical.fst(112,2-113,42)
              (= (Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x0 @x2) @x6))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(112,2-112,16)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Prims.unit)
                 ;; def=FStar.Classical.fsti(94,12-94,24); use=FStar.Classical.fst(112,2-112,16)
                 (implies
                  ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(112,18-112,19)
                  (Valid
                   ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(112,18-112,19)
                   @x0)
                  ;; def=FStar.Classical.fst(112,31-112,38); use=FStar.Classical.fst(112,2-112,16)
                  (Valid
                   ;; def=FStar.Classical.fst(112,31-112,38); use=FStar.Classical.fst(112,2-112,16)
                   (ApplyTT @x2 Tm_unit))))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Classical.fst(112,2-113,42)
                (and
                 ;; def=FStar.Classical.fst(112,2-113,42); use=FStar.Classical.fst(112,2-113,42)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 (Prims.squash @x1))
                    ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(113,36-113,38)
                    (or
                     label_4
                     ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
                     (Valid
                      ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
                      @x0)
                     ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
                     (Valid
                      ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
                      @x1)))
                   :qid @query.6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Classical.fst(112,2-113,42)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (Tm_arrow_6f46a0804db9776e173903b651a856c3 @x1))
                     ;; def=FStar.Classical.fsti(93,32-93,33); use=FStar.Classical.fst(112,2-113,42)
                     (= (Tm_abs_df3c6f5db9b86f2741804599abeac5cc @x1 @x2) @x8))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(113,2-113,16)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.Classical.fsti(94,12-94,24); use=FStar.Classical.fst(113,2-113,16)
                        (implies
                         ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(113,18-113,19)
                         (Valid
                          ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(113,18-113,19)
                          @x1)
                         ;; def=FStar.Classical.fst(113,31-113,38); use=FStar.Classical.fst(113,2-113,16)
                         (Valid
                          ;; def=FStar.Classical.fst(113,31-113,38); use=FStar.Classical.fst(113,2-113,16)
                          (ApplyTT @x2 Tm_unit))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(113,2-113,16)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(113,2-113,16)
                        (ApplyTT @x5 @x9)))
                      :qid @query.8)))
                   :qid @query.7))))
               :qid @query.5)))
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

; QUERY ID: (FStar.Classical.or_elim, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_kinding_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
      (or
       ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
       (Valid
        ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
        @x2)
       ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
       (Valid
        ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named refinement_interpretation_Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; haseq for Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x0 @x1))))
    :qid haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
  :named haseqTm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e))
; _: squash (l \/ r) -> prop
(declare-fun Tm_arrow_3ac69b6484416c12a2cd6805175a05ce (Term Term) Term)
; kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named kinding_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_pre_typing_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
; interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(355,15-355,31); use=FStar.Classical.fst(111,4-111,11)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_fe5dc86c0b5ea8bea91e659ca9e2937e @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
  :named FStar.Classical_interpretation_Tm_arrow_3ac69b6484416c12a2cd6805175a05ce))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(112,2-113,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(declare-fun Tm_refine_d60058614d6d8dd54590aca21c01d92c (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_kinding_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Classical.fst(111,4-111,11)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Classical.fst(111,4-111,11)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fst(111,4-111,11)
           (Valid
            ;; def=FStar.Classical.fsti(356,23-356,32); use=FStar.Classical.fst(111,4-111,11)
            (ApplyTT @x2 Tm_unit)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(111,4-111,11)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Classical.fst(111,4-111,11)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
    :qid refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named refinement_interpretation_Tm_refine_d60058614d6d8dd54590aca21c01d92c))
; haseq for Tm_refine_d60058614d6d8dd54590aca21c01d92c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(356,17-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x0))))
    :qid haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
  :named haseqTm_refine_d60058614d6d8dd54590aca21c01d92c))
; _: squash l -> Lemma (ensures goal ())
(declare-fun Tm_arrow_07794d156b4d35133a80018e1577c78d (Term Term) Term)
; kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named kinding_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x2 @x3)))
    :qid FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_pre_typing_Tm_arrow_07794d156b4d35133a80018e1577c78d))
; interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2))
     (and
      ;; def=FStar.Classical.fsti(354,8-356,32); use=FStar.Classical.fst(111,4-111,11)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_d60058614d6d8dd54590aca21c01d92c @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x1 @x2)))
    :qid FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))
  :named FStar.Classical_interpretation_Tm_arrow_07794d156b4d35133a80018e1577c78d))

; Encoding query formula : forall (l: Prims.prop) (r: Prims.prop) (goal: (_: Prims.squash (l \/ r) -> Prims.prop)).
;   (forall (_: Prims.squash l) (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) l \/ r) /\
;   (forall (hl: (_: Prims.squash l -> FStar.Pervasives.Lemma (ensures goal ()))).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;       forall (_: Prims.squash r) (_: Prims.squash Prims.l_True).
;         (* - Could not prove post-condition *) l \/ r)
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.prop)
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_3ac69b6484416c12a2cd6805175a05ce @x0 @x1)))
      (and
       ;; def=FStar.Classical.fst(112,2-113,42); use=FStar.Classical.fst(112,2-113,42)
       (forall ((@x3 Term) (@x4 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.squash @x0))
           (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
          ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
          (or
           label_1
           ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
           (Valid
            ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
            @x0)
           ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
           (Valid
            ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
            @x1)))
         :qid @query.1))
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_arrow_07794d156b4d35133a80018e1577c78d @x0 @x2))
          ;; def=FStar.Classical.fst(112,2-113,42); use=FStar.Classical.fst(112,2-113,42)
          (forall ((@x4 Term) (@x5 Term))
           (! (implies
             (and
              (HasType @x4 (Prims.squash @x1))
              (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
             ;; def=FStar.Classical.fsti(355,15-355,23); use=FStar.Classical.fst(111,4-111,11)
             (or
              label_2
              ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
              (Valid
               ;; def=FStar.Classical.fst(111,13-111,14); use=FStar.Classical.fst(111,13-111,14)
               @x0)
              ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
              (Valid
               ;; def=FStar.Classical.fst(111,16-111,17); use=FStar.Classical.fst(111,16-111,17)
               @x1)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Classical.or_elim, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). p \/ ~p ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let excluded_middle’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Classical.fst(115,32-115,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Classical.fsti(361,47-361,56); use=FStar.Classical.fst(115,32-115,34)
              (or
               label_2
               ;; def=FStar.Classical.fst(115,21-115,22); use=FStar.Classical.fst(115,21-115,22)
               (Valid
                ;; def=FStar.Classical.fst(115,21-115,22); use=FStar.Classical.fst(115,21-115,22)
                @x0)
               ;; def=FStar.Classical.fsti(361,53-361,55); use=FStar.Classical.fst(115,32-115,34)
               (not
                ;; def=FStar.Classical.fst(115,21-115,22); use=FStar.Classical.fst(115,21-115,22)
                (Valid
                 ;; def=FStar.Classical.fst(115,21-115,22); use=FStar.Classical.fst(115,21-115,22)
                 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(115,32-115,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(115,32-115,34)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(115,32-115,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Classical.fst(115,32-115,34)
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

; QUERY ID: (FStar.Classical.excluded_middle, 1)
; STATUS: unsat
