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

(declare-fun FStar.BV.bv_t (Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name FStar.BV.bv_t; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(46,4-46,8); use=FStar.BV.fsti(46,4-46,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BV.bv_t @x0) Prims.eqtype))
    :pattern ((FStar.BV.bv_t @x0))
    :qid typing_FStar.BV.bv_t))
  :named typing_FStar.BV.bv_t))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(27,19-27,55); use=FStar.Tactics.BV.Lemmas.fsti(27,19-27,24)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (z: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (w == y)).
;                         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                         n > 0 ==> n >= 0)))))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash (x == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvand’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(25,28-25,29)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(25,28-25,29)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(25,28-25,29)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(25,43-25,44)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(25,43-25,44)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(25,43-25,44)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,36-24,37)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(24,51-24,52)
                            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55); use=FStar.Tactics.BV.Lemmas.fsti(24,0-27,55)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(27,33-27,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(27,33-27,34)
       (or
        label_7
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(27,33-27,34)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvand (Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.BV.bvand; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(108,4-108,9); use=FStar.BV.fsti(108,4-108,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvand @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvand @x0 @x1 @x2))
    :qid typing_FStar.BV.bvand))
  :named typing_FStar.BV.bvand))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (pf1: Prims.squash (w == y))
;   (pf2: Prims.squash (x == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvand w x == FStar.BV.bvand y z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvand’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(27,25-27,55); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(27,25-27,55); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
               (= (FStar.BV.bvand @x0 @x1 @x2) (FStar.BV.bvand @x0 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(26,26-26,34); use=FStar.Tactics.BV.Lemmas.fst(24,4-24,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (z: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (w == y)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvand’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,16-24,17)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(24,40-24,42)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvand, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(32,19-32,49); use=FStar.Tactics.BV.Lemmas.fsti(32,19-32,24)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (z: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (w == y)).
;                         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                         n > 0 ==> n >= 0)))))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash (x == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvxor’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(30,28-30,29)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(30,28-30,29)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(30,28-30,29)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(30,43-30,44)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(30,43-30,44)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(30,43-30,44)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,51-29,52)
                            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49); use=FStar.Tactics.BV.Lemmas.fsti(29,0-32,49)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(32,25-32,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(29,36-29,37)
       (or
        label_7
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(32,25-32,49)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvxor (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvxor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(119,4-119,9); use=FStar.BV.fsti(119,4-119,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvxor @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvxor @x0 @x1 @x2))
    :qid typing_FStar.BV.bvxor))
  :named typing_FStar.BV.bvxor))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (pf1: Prims.squash (w == y))
;   (pf2: Prims.squash (x == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvxor w x == FStar.BV.bvxor y z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvxor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(32,25-32,49); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(32,25-32,49); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
               (= (FStar.BV.bvxor @x0 @x1 @x2) (FStar.BV.bvxor @x0 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvxor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(31,26-31,34); use=FStar.Tactics.BV.Lemmas.fst(25,4-25,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (z: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (w == y)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvxor’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,16-25,17)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(25,40-25,42)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvxor, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(37,19-37,47); use=FStar.Tactics.BV.Lemmas.fsti(37,19-37,24)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (z: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (w == y)).
;                         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                         n > 0 ==> n >= 0)))))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash (x == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvor’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(35,28-35,29)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(35,28-35,29)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(35,28-35,29)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(35,43-35,44)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(35,43-35,44)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(35,43-35,44)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,50-34,51)
                            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47); use=FStar.Tactics.BV.Lemmas.fsti(34,0-37,47)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(37,25-37,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(34,35-34,36)
       (or
        label_7
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(37,25-37,47)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvor (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(130,4-130,8); use=FStar.BV.fsti(130,4-130,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvor @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvor @x0 @x1 @x2))
    :qid typing_FStar.BV.bvor))
  :named typing_FStar.BV.bvor))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (pf1: Prims.squash (w == y))
;   (pf2: Prims.squash (x == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvor w x == FStar.BV.bvor y z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(37,25-37,47); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(37,25-37,47); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
               (= (FStar.BV.bvor @x0 @x1 @x2) (FStar.BV.bvor @x0 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(36,26-36,34); use=FStar.Tactics.BV.Lemmas.fst(26,4-26,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (z: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (w == y)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvor’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,15-26,16)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(26,39-26,41)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvor, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshl (Term Term Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BV.bvshl; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(155,4-155,9); use=FStar.BV.fsti(155,4-155,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvshl @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshl @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshl))
  :named typing_FStar.BV.bvshl))
; free var typing
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
; free var typing
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(41,17-41,47); use=FStar.Tactics.BV.Lemmas.fsti(41,17-41,22)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==>
;                 (FStar.UInt.size x n ==> x >= 0) /\
;                 (forall (any_result: FStar.UInt.uint_t n).
;                     x == any_result ==>
;                     (forall (any_result: FStar.BV.bv_t n).
;                         FStar.BV.bvshl w x == any_result ==> FStar.UInt.size x n ==> x >= 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvshl’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(39,53-39,54)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,53-39,54)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,53-39,54)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(40,26-40,27)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(40,26-40,27)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(40,26-40,27)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47); use=FStar.Tactics.BV.Lemmas.fsti(39,0-41,47)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(39,36-39,37)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-155,59); use=FStar.Tactics.BV.Lemmas.fsti(41,24-41,29)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                  (= (FStar.BV.bv_t @x0) @x8))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                 (and
                  (implies
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(41,32-41,33)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(41,32-41,33)
                    (FStar.UInt.size @x2 @x0))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(41,32-41,33)
                   (or
                    label_6
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(41,32-41,33)
                    (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.UInt.uint_t @x0))
                      ;; def=FStar.BV.fsti(155,34-155,35); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                      (= @x2 @x9))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.BV.bv_t @x0))
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47)
                         (= (FStar.BV.bvshl @x0 @x1 @x2) @x10)
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(41,45-41,46)
                         (Valid
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(41,45-41,46)
                          (FStar.UInt.size @x2 @x0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(41,45-41,46)
                        (or
                         label_7
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(41,45-41,46)
                         (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.9)))
                    :qid @query.8))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fst(27,4-27,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fst(27,4-27,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fst(27,4-27,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(40,39-40,47); use=FStar.Tactics.BV.Lemmas.fst(27,4-27,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (w == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvshl w x == FStar.BV.bvshl y x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvshl’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(41,23-41,47); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
               (= (FStar.BV.bvshl @x0 @x1 @x2) (FStar.BV.bvshl @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshl, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvshl’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,16-27,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,16-27,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,16-27,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,16-27,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(27,32-27,34)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshl, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshr (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvshr; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(183,4-183,9); use=FStar.BV.fsti(183,4-183,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvshr @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshr @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshr))
  :named typing_FStar.BV.bvshr))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(45,15-45,51); use=FStar.Tactics.BV.Lemmas.fsti(45,15-45,20)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==>
;                 (FStar.UInt.size x n ==> x >= 0) /\
;                 (forall (any_result: FStar.UInt.uint_t n).
;                     x == any_result ==>
;                     (forall (any_result: FStar.BV.bv_t n).
;                         FStar.BV.bvshr w x == any_result ==> FStar.UInt.size x n ==> x >= 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvshr’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(43,51-43,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,51-43,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,51-43,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(44,23-44,24)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(44,23-44,24)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(44,23-44,24)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(43,35-43,36)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51); use=FStar.Tactics.BV.Lemmas.fsti(43,0-45,51)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(45,29-45,30)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,29-45,30)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,29-45,30)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-183,59); use=FStar.Tactics.BV.Lemmas.fsti(45,22-45,27)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                  (= (FStar.BV.bv_t @x0) @x8))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                 (and
                  (implies
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(45,33-45,34)
                   (Valid
                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(45,33-45,34)
                    (FStar.UInt.size @x2 @x0))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,33-45,34)
                   (or
                    label_6
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,33-45,34)
                    (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.UInt.uint_t @x0))
                      ;; def=FStar.BV.fsti(183,34-183,35); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                      (= @x2 @x9))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.BV.bv_t @x0))
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51)
                         (= (FStar.BV.bvshr @x0 @x1 @x2) @x10)
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(45,49-45,50)
                         (Valid
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Tactics.BV.Lemmas.fsti(45,49-45,50)
                          (FStar.UInt.size @x2 @x0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,49-45,50)
                        (or
                         label_7
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(45,49-45,50)
                         (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.9)))
                    :qid @query.8))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fst(28,4-28,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fst(28,4-28,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fst(28,4-28,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(44,35-44,43); use=FStar.Tactics.BV.Lemmas.fst(28,4-28,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (w == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvshr w x == FStar.BV.bvshr y x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvshr’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(45,21-45,51); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
               (= (FStar.BV.bvshr @x0 @x1 @x2) (FStar.BV.bvshr @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshr, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvshr’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,16-28,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,16-28,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,16-28,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,16-28,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(28,32-28,34)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvshr, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(49,15-49,51); use=FStar.Tactics.BV.Lemmas.fsti(49,15-49,20)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.UInt.uint_t n {x <> 0}).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.UInt.uint_t n {x <> 0})
;     (y: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvdiv’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(47,51-47,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,51-47,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,51-47,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(48,22-48,23)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(48,22-48,23)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(48,22-48,23)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(47,35-47,36)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51); use=FStar.Tactics.BV.Lemmas.fsti(47,0-49,51)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(49,29-49,30)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(49,29-49,30)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(49,29-49,30)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvdiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvdiv (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvdiv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(283,4-283,9); use=FStar.BV.fsti(283,4-283,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.BV.bvdiv @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvdiv @x0 @x1 @x2))
    :qid typing_FStar.BV.bvdiv))
  :named typing_FStar.BV.bvdiv))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fst(29,4-29,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fst(29,4-29,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fst(29,4-29,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(48,34-48,42); use=FStar.Tactics.BV.Lemmas.fst(29,4-29,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.UInt.uint_t n {x <> 0})
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (w == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvdiv w x == FStar.BV.bvdiv y x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvdiv’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(49,21-49,51); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(49,21-49,51); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
               (= (FStar.BV.bvdiv @x0 @x1 @x2) (FStar.BV.bvdiv @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvdiv, 2)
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

; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.UInt.uint_t n {x <> 0}).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvdiv’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,16-29,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,16-29,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,16-29,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,16-29,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(29,32-29,34)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvdiv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(53,15-53,51); use=FStar.Tactics.BV.Lemmas.fsti(53,15-53,20)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.UInt.uint_t n {x <> 0}).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.UInt.uint_t n {x <> 0})
;     (y: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvmod’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(51,51-51,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,51-51,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,51-51,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(52,22-52,23)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(52,22-52,23)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(52,22-52,23)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(51,35-51,36)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51); use=FStar.Tactics.BV.Lemmas.fsti(51,0-53,51)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(53,29-53,30)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(53,29-53,30)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(53,29-53,30)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmod (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvmod; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(310,4-310,9); use=FStar.BV.fsti(310,4-310,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.BV.bvmod @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmod @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmod))
  :named typing_FStar.BV.bvmod))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fst(30,4-30,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fst(30,4-30,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fst(30,4-30,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(52,34-52,42); use=FStar.Tactics.BV.Lemmas.fst(30,4-30,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.UInt.uint_t n {x <> 0})
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (w == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvmod w x == FStar.BV.bvmod y x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvmod’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(53,21-53,51); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(53,21-53,51); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
               (= (FStar.BV.bvmod @x0 @x1 @x2) (FStar.BV.bvmod @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmod, 2)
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

; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.UInt.uint_t n {x <> 0}).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvmod’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,16-30,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,16-30,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,16-30,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,16-30,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(30,32-30,34)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmod, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(57,15-57,51); use=FStar.Tactics.BV.Lemmas.fsti(57,15-57,20)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvmul’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(55,51-55,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,51-55,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,51-55,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(56,22-56,23)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(56,22-56,23)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(56,22-56,23)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(55,35-55,36)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51); use=FStar.Tactics.BV.Lemmas.fsti(55,0-57,51)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(57,29-57,30)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(57,29-57,30)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(57,29-57,30)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmul, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmul (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvmul; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(335,4-335,9); use=FStar.BV.fsti(335,4-335,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.BV.bvmul @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmul @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmul))
  :named typing_FStar.BV.bvmul))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fst(31,4-31,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fst(31,4-31,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fst(31,4-31,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(56,34-56,42); use=FStar.Tactics.BV.Lemmas.fst(31,4-31,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (w == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvmul w x == FStar.BV.bvmul y x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvmul’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(57,21-57,51); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(57,21-57,51); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
               (= (FStar.BV.bvmul @x0 @x1 @x2) (FStar.BV.bvmul @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmul, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvmul’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,16-31,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,16-31,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,16-31,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,16-31,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(31,32-31,34)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvmul, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(62,14-62,44); use=FStar.Tactics.BV.Lemmas.fsti(62,14-62,19)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (z: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (w == y)).
;                         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                         n > 0 ==> n >= 0)))))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash (x == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvadd’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(60,23-60,24)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(60,23-60,24)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(60,23-60,24)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(60,38-60,39)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(60,38-60,39)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(60,38-60,39)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,51-59,52)
                            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44); use=FStar.Tactics.BV.Lemmas.fsti(59,0-62,44)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(62,20-62,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(59,36-59,37)
       (or
        label_7
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(62,20-62,44)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvadd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvadd (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvadd; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(261,4-261,9); use=FStar.BV.fsti(261,4-261,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvadd @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvadd @x0 @x1 @x2))
    :qid typing_FStar.BV.bvadd))
  :named typing_FStar.BV.bvadd))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (pf1: Prims.squash (w == y))
;   (pf2: Prims.squash (x == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvadd w x == FStar.BV.bvadd y z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvadd’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(62,20-62,44); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(62,20-62,44); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
               (= (FStar.BV.bvadd @x0 @x1 @x2) (FStar.BV.bvadd @x0 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvadd, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(61,21-61,29); use=FStar.Tactics.BV.Lemmas.fst(32,4-32,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (z: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (w == y)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvadd’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,16-32,17)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(32,40-32,42)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvadd, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(67,14-67,44); use=FStar.Tactics.BV.Lemmas.fsti(67,14-67,19)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (w: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (x: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (y: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (z: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (w == y)).
;                         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                         n > 0 ==> n >= 0)))))) /\
; (forall (n: Prims.pos)
;     (w: FStar.BV.bv_t n)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (w == y))
;     (_: Prims.squash (x == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.cong_bvsub’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(65,23-65,24)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(65,23-65,24)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(65,23-65,24)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(65,38-65,39)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(65,38-65,39)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(65,38-65,39)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
                           (or
                            label_6
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,51-64,52)
                            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44); use=FStar.Tactics.BV.Lemmas.fsti(64,0-67,44)
    (forall
      ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(67,20-67,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(64,36-64,37)
       (or
        label_7
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(67,20-67,44)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvsub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvsub (Term Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.bvsub; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(272,4-272,9); use=FStar.BV.fsti(272,4-272,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvsub @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvsub @x0 @x1 @x2))
    :qid typing_FStar.BV.bvsub))
  :named typing_FStar.BV.bvsub))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (w: FStar.BV.bv_t n)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (pf1: Prims.squash (w == y))
;   (pf2: Prims.squash (x == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvsub w x == FStar.BV.bvsub y z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cong_bvsub’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(67,20-67,44); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(67,20-67,44); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
               (= (FStar.BV.bvsub @x0 @x1 @x2) (FStar.BV.bvsub @x0 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvsub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(66,21-66,29); use=FStar.Tactics.BV.Lemmas.fst(33,4-33,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (w: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (x: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (y: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (z: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (w == y)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let cong_bvsub’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,16-33,17)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(33,40-33,42)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.cong_bvsub, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.int2bv (Term Term) Term)
; free var typing
;;; Fact-ids: Name FStar.BV.int2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(66,4-66,10); use=FStar.BV.fsti(66,4-66,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.BV.int2bv @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.int2bv @x0 @x1))
    :qid typing_FStar.BV.int2bv))
  :named typing_FStar.BV.int2bv))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_aa61d08cb2b82c11785e865870bb7288 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named refinement_kinding_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49)
      (= (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named refinement_interpretation_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
; haseq for Tm_refine_aa61d08cb2b82c11785e865870bb7288
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2))))
    :qid haseqTm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named haseqTm_refine_aa61d08cb2b82c11785e865870bb7288))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,53-71,67); use=FStar.Tactics.BV.Lemmas.fsti(71,53-71,58)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;             n > 0 ==> n >= 0))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (_: Prims.squash (FStar.BV.int2bv x == FStar.BV.int2bv y))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.eq_to_bv’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(70,35-70,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(70,35-70,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(70,35-70,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(70,52-70,53)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(70,52-70,53)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(70,52-70,53)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.UInt.uint_t @x0))
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(71,30-71,31)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(71,30-71,31)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(71,30-71,31)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67); use=FStar.Tactics.BV.Lemmas.fsti(70,0-71,67)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(71,59-71,67)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(70,35-70,36)
       (or
        label_4
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(71,59-71,67)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.3))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.eq_to_bv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_aa61d08cb2b82c11785e865870bb7288 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named refinement_kinding_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fst(34,4-34,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fst(34,4-34,12)
      (= (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named refinement_interpretation_Tm_refine_aa61d08cb2b82c11785e865870bb7288))
; haseq for Tm_refine_aa61d08cb2b82c11785e865870bb7288
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(71,21-71,49); use=FStar.Tactics.BV.Lemmas.fst(34,4-34,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2))))
    :qid haseqTm_refine_aa61d08cb2b82c11785e865870bb7288))
  :named haseqTm_refine_aa61d08cb2b82c11785e865870bb7288))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (pf: Prims.squash (FStar.BV.int2bv x == FStar.BV.int2bv y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x == y ==> p pure_result) ==>
;     FStar.BV.int2bv x = FStar.BV.int2bv y /\
;     (forall (pure_result: Prims.unit). x = y ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_to_bv’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (Tm_refine_aa61d08cb2b82c11785e865870bb7288 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(71,59-71,67); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(71,59-71,67); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
               (= @x1 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
         (and
          ;; def=FStar.BV.fsti(76,22-76,43); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,41)
          (or
           label_3
           ;; def=FStar.BV.fsti(76,22-76,43); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,41)
           (= (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.BV.fsti(76,54-76,59); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,41)
              (= @x1 @x2))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
              (ApplyTT @x4 @x5)))
            :qid @query.3))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.eq_to_bv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;           n > 0 ==> n >= 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let eq_to_bv’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,14-34,15)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,14-34,15)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,14-34,15)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(34,27-34,48)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.eq_to_bv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.lt_to_bv’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67); use=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67); use=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(73,35-73,36)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(73,35-73,36)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(73,35-73,36)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67); use=FStar.Tactics.BV.Lemmas.fsti(73,0-74,67)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(73,52-73,53)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(73,52-73,53)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(73,52-73,53)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.lt_to_bv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvult (Term Term Term) Term)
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
;;; Fact-ids: Name FStar.BV.bvult; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(252,4-252,9); use=FStar.BV.fsti(252,4-252,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvult @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.BV.bvult @x0 @x1 @x2))
    :qid typing_FStar.BV.bvult))
  :named typing_FStar.BV.bvult))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (pf: Prims.squash (FStar.BV.bvult (FStar.BV.int2bv x) (FStar.BV.int2bv y))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x < y ==> p pure_result) ==>
;     FStar.BV.bvult (FStar.BV.int2bv x) (FStar.BV.int2bv y) /\
;     (forall (pure_result: Prims.unit). x < y ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lt_to_bv’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType
        @x3
        (Prims.squash
         (Prims.b2t (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(74,60-74,67); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(74,60-74,67); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
         (and
          ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,45)
          (or
           label_3
           ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,45)
           (BoxBool_proj_0 (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.BV.fsti(258,71-258,76); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,45)
              (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
              (ApplyTT @x4 @x5)))
            :qid @query.3))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.lt_to_bv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lt_to_bv’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(35,14-35,15)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(35,14-35,15)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(35,27-35,52)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.lt_to_bv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))




(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(82,10-82,24); use=FStar.Tactics.BV.Lemmas.fsti(82,10-82,15)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.BV.bv_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.BV.bv_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (w: FStar.BV.bv_t n).
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (x == z)).
;                         (n > 0 ==> n >= 0) /\
;                         (forall (_: Prims.squash (y == w)).
;                             (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                             n > 0 ==> n >= 0))))))) /\
; (forall (n: Prims.pos)
;     (x: FStar.BV.bv_t n)
;     (y: FStar.BV.bv_t n)
;     (z: FStar.BV.bv_t n)
;     (w: FStar.BV.bv_t n)
;     (_: Prims.squash (x == z))
;     (_: Prims.squash (y == w))
;     (_: Prims.squash (z == w))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.trans’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
   (and
    ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,75-80,76)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,75-80,76)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,75-80,76)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                    (forall ((@x4 Term))
                     (! (implies
                       (HasType @x4 (FStar.BV.bv_t @x0))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
                         (or
                          label_5
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                        (forall ((@x5 Term))
                         (! (implies
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                           (and
                            (implies
                             ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
                             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
                             (or
                              label_6
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,45-80,46)
                              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                            ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
                            (forall ((@x6 Term))
                             (! (implies
                               (and
                                (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
                                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                               (or
                                label_7
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,60-80,61)
                                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                              :qid @query.6))))
                          :qid @query.5))))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24); use=FStar.Tactics.BV.Lemmas.fsti(80,0-82,24)
    (forall
      ((@x0 Term)
       (@x1 Term)
       (@x2 Term)
       (@x3 Term)
       (@x4 Term)
       (@x5 Term)
       (@x6 Term)
       (@x7 Term)
       (@x8 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (FStar.BV.bv_t @x0))
        (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
        (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
        (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4))
        (HasType @x8 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(82,16-82,24)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(80,30-80,31)
       (or
        label_8
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(82,16-82,24)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.7))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))


; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (w: FStar.BV.bv_t n)
;   (pf1: Prims.squash (x == z))
;   (pf2: Prims.squash (y == w))
;   (pf3: Prims.squash (z == w)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x == y ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let trans’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x3 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
          (forall ((@x9 Term))
           (! (implies
             (and
              (or label_1 (HasType @x9 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(82,16-82,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(82,16-82,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
               (= @x1 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x9 Term))
          (! (implies
            (HasType @x9 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x8 @x9)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(81,17-81,25); use=FStar.Tactics.BV.Lemmas.fst(36,4-36,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (w: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (x == z)).
;                       (n > 0 ==> n >= 0) /\
;                       (forall (pf2: Prims.squash (y == w)).
;                           (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                           n > 0 ==> n >= 0))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let trans’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                          (and
                           (implies
                            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
                            (or
                             label_6
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
                               ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,11-36,12)
                              (or
                               label_7
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(36,39-36,41)
                               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                             :qid @query.6))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (w: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (_: Prims.squash (x == z)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.trans_lt’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(84,33-84,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,33-84,34)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,33-84,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(84,48-84,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,48-84,49)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,48-84,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(84,63-84,64)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,63-84,64)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,63-84,64)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(84,78-84,79)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,78-84,79)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(84,78-84,79)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(85,22-85,23)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(85,22-85,23)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(85,22-85,23)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30); use=FStar.Tactics.BV.Lemmas.fsti(84,0-86,30)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(85,45-85,46)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(85,45-85,46)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(85,45-85,46)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))

; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.BV.bv_t n)
;   (y: FStar.BV.bv_t n)
;   (z: FStar.BV.bv_t n)
;   (w: FStar.BV.bv_t n)
;   (pf1: Prims.squash (x == z))
;   (pf2: Prims.squash (y == w))
;   (pf3: Prims.squash (FStar.BV.bvult z w)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bvult x y ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let trans_lt’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x4))
       (HasType @x7 (Prims.squash (Prims.b2t (FStar.BV.bvult @x0 @x3 @x4)))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
          (forall ((@x9 Term))
           (! (implies
             (and
              (or label_1 (HasType @x9 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(86,16-86,30); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(86,16-86,30); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
               (BoxBool_proj_0 (FStar.BV.bvult @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x9 Term))
          (! (implies
            (HasType @x9 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x8 @x9)))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(85,10-85,29); use=FStar.Tactics.BV.Lemmas.fst(37,4-37,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.BV.bv_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.BV.bv_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (w: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (x == z)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let trans_lt’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.BV.bv_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.BV.bv_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,14-37,15)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(37,42-37,44)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35)
      (= (FStar.BV.int2bv @x2 @x3) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; haseq for Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2))))
    :qid haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (w: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (_: Prims.squash (FStar.BV.int2bv x == z)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Tactics.BV.Lemmas.trans_lt2’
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
   ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(88,36-88,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,36-88,37)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,36-88,37)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(88,53-88,54)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,53-88,54)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,53-88,54)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(88,68-88,69)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,68-88,69)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,68-88,69)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(88,83-88,84)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,83-88,84)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(88,83-88,84)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(89,26-89,27)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(89,26-89,27)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(89,26-89,27)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       ;; def=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23); use=FStar.Tactics.BV.Lemmas.fsti(88,0-90,23)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fsti(89,55-89,56)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(89,55-89,56)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fsti(89,55-89,56)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
      (= (FStar.BV.int2bv @x2 @x3) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; haseq for Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2))))
    :qid haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))

; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (w: FStar.BV.bv_t n)
;   (pf1: Prims.squash (FStar.BV.int2bv x == z))
;   (pf2: Prims.squash (FStar.BV.int2bv y == w))
;   (pf3: Prims.squash (FStar.BV.bvult z w)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). x < y ==> p pure_result) ==>
;     FStar.BV.bvult (FStar.BV.int2bv x) (FStar.BV.int2bv y) /\
;     (forall (pure_result: Prims.unit). x < y ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let trans_lt2’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (FStar.BV.bv_t @x0))
       (HasType @x5 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x3))
       (HasType @x6 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x2 @x4))
       (HasType @x7 (Prims.squash (Prims.b2t (FStar.BV.bvult @x0 @x3 @x4)))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
          (forall ((@x9 Term))
           (! (implies
             (and
              (or label_1 (HasType @x9 Prims.unit))
              ;; def=FStar.Tactics.BV.Lemmas.fsti(90,16-90,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
              (or
               label_2
               ;; def=FStar.Tactics.BV.Lemmas.fsti(90,16-90,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
         (and
          ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,61)
          (or
           label_3
           ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,61)
           (BoxBool_proj_0 (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 Prims.unit)
              ;; def=FStar.BV.fsti(258,71-258,76); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,61)
              (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
              (ApplyTT @x8 @x9)))
            :qid @query.3))))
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

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_kinding_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
      (= (FStar.BV.int2bv @x2 @x3) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named refinement_interpretation_Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; haseq for Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.BV.Lemmas.fsti(89,17-89,35); use=FStar.Tactics.BV.Lemmas.fst(38,4-38,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x2))))
    :qid haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
  :named haseqTm_refine_4bbbd6f11b25aac1398a0fe769fa12ff))
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (w: FStar.BV.bv_t n).
;                   (n > 0 ==> n >= 0) /\
;                   (forall (pf1: Prims.squash (FStar.BV.int2bv x == z)).
;                       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let trans_lt2’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 (FStar.BV.bv_t @x0))
                      (and
                       (implies
                        ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
                        (or
                         label_5
                         ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_refine_4bbbd6f11b25aac1398a0fe769fa12ff @x0 @x1 @x3))
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,15-38,16)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Tactics.BV.Lemmas.fst(38,43-38,65)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.5))))
                     :qid @query.4))))
                 :qid @query.3))))
             :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.BV.Lemmas.trans_lt2, 3)
; STATUS: unsat
