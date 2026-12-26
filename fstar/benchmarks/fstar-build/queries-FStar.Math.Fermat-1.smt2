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
(declare-fun Prims.int () Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,23-12,65); use=FStar.Math.Fermat.fst(12,23-12,28)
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
; Encoding query formula : forall (k: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) k > 0 ==> k >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Fermat.pow_zero’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Math.Fermat.fst(12,0-12,65); use=FStar.Math.Fermat.fst(12,0-12,65)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Fermat.fst(12,44-12,45)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(12,44-12,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(12,44-12,45)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.Math.Fermat.pow_zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Fermat.pow (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Math.Fermat.pow.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Math.Fermat.pow; Namespace FStar.Math.Fermat
(assert
 (! ;; def=FStar.Math.Fermat.fsti(26,8-26,11); use=FStar.Math.Fermat.fsti(26,8-26,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Math.Fermat.pow @x0 @x1) (FStar.Math.Fermat.pow.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.Math.Fermat.pow @x0 @x1))
    :qid @fuel_correspondence_FStar.Math.Fermat.pow.fuel_instrumented))
  :named @fuel_correspondence_FStar.Math.Fermat.pow.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Math.Fermat.pow; Namespace FStar.Math.Fermat
(assert
 (! ;; def=FStar.Math.Fermat.fsti(26,8-26,11); use=FStar.Math.Fermat.fsti(26,8-26,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Math.Fermat.pow.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.Math.Fermat.pow.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.Math.Fermat.pow.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.Math.Fermat.pow.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Math.Fermat.pow.fuel_instrumented))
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
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; Equation for fuel-instrumented recursive function: FStar.Math.Fermat.pow
;;; Fact-ids: Name FStar.Math.Fermat.pow; Namespace FStar.Math.Fermat
(assert
 (! ;; def=FStar.Math.Fermat.fsti(26,8-26,11); use=FStar.Math.Fermat.fsti(26,8-26,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.int) (HasType @x2 Prims.nat))
     (=
      (FStar.Math.Fermat.pow.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (BoxInt 1)
        (Prims.op_Star
         @x1
         (FStar.Math.Fermat.pow.fuel_instrumented @u0 @x1 (Prims.op_Subtraction @x2 (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.Math.Fermat.pow.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.Math.Fermat.pow.fuel_instrumented))
  :named equation_with_fuel_FStar.Math.Fermat.pow.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Math.Fermat.pow; Namespace FStar.Math.Fermat
(assert
 (! ;; def=FStar.Math.Fermat.fsti(26,8-26,11); use=FStar.Math.Fermat.fsti(26,8-26,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.int) (HasType @x2 Prims.nat))
     (HasType (FStar.Math.Fermat.pow.fuel_instrumented @u0 @x1 @x2) Prims.int))
    :pattern ((FStar.Math.Fermat.pow.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.Math.Fermat.pow.fuel_instrumented))
  :named token_correspondence_FStar.Math.Fermat.pow.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Math.Fermat.pow; Namespace FStar.Math.Fermat
(assert
 (! ;; def=FStar.Math.Fermat.fsti(26,8-26,11); use=FStar.Math.Fermat.fsti(26,8-26,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.Math.Fermat.pow @x0 @x1) Prims.int))
    :pattern ((FStar.Math.Fermat.pow @x0 @x1))
    :qid typing_FStar.Math.Fermat.pow))
  :named typing_FStar.Math.Fermat.pow))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_Equality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid typing_Prims.op_Equality))
  :named typing_Prims.op_Equality))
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
; k : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Math.Fermat.pow_zero (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Math.Fermat.pow_zero@tok () Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fd149e19327432a79cf8e6b2f7225f8c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_fd149e19327432a79cf8e6b2f7225f8c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,14-16,25); use=FStar.Math.Fermat.fst(16,9-16,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,9-16,17)
      ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,9-16,17)
      (Valid
       ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,9-16,17)
       (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 x_f26957a7e62b271a8736230b1e9c83c1_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
    :qid refinement_interpretation_Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
  :named refinement_interpretation_Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
; haseq for Tm_refine_fd149e19327432a79cf8e6b2f7225f8c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
   (Valid (Prims.hasEq U_zero Prims.pos)))
  :named haseqTm_refine_fd149e19327432a79cf8e6b2f7225f8c))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.Math.Fermat.pow 0 k == 0 ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (k == 1 ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(k = 1) ==>
;         (forall (b: Prims.int).
;             k == b ==>
;             k - 1 > 0 /\ k - 1 << k /\
;             (forall (return_val: k: Prims.pos{k << k}).
;                 return_val == k - 1 ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.Math.Fermat.pow 0 (k - 1) == 0 ==> k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pow_zero’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(14,2-16,25)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Fermat.fst(14,2-16,25)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Math.Fermat.fst(12,38-12,50); use=FStar.Math.Fermat.fst(14,2-16,25)
           (or
            label_2
            ;; def=FStar.Math.Fermat.fst(12,38-12,50); use=FStar.Math.Fermat.fst(14,2-16,25)
            (= (FStar.Math.Fermat.pow (BoxInt 0) x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt 0))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(14,2-16,25)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(14,2-16,25)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(14,2-16,25)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(14,2-16,25)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Fermat.fst(14,2-16,25)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Fermat.fst(14,2-16,25)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Fermat.fst(14,2-16,25)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Fermat.fst(14,2-16,25)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Fermat.fst(14,2-16,25)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Fermat.fst(14,2-16,25)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Fermat.fst(14,2-16,25)
         (and
          (implies
           ;; def=FStar.Math.Fermat.fst(13,17-15,5); use=FStar.Math.Fermat.fst(14,8-15,5)
           (= x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Fermat.fst(14,2-16,25)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Fermat.fst(14,2-16,25)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Fermat.fst(14,2-16,25)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Fermat.fst(14,2-16,25)
           (not
            ;; def=FStar.Math.Fermat.fst(13,17-15,5); use=FStar.Math.Fermat.fst(14,8-15,5)
            (= x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Fermat.fst(14,2-16,25)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.Math.Fermat.fst(13,17-16,5); use=FStar.Math.Fermat.fst(14,8-16,5)
               (= x_f26957a7e62b271a8736230b1e9c83c1_0 @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Fermat.fst(14,2-16,25)
              (and
               ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Fermat.fst(16,18-16,25)
               (or
                label_3
                ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Fermat.fst(16,18-16,25)
                (>
                 (BoxInt_proj_0
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,18-16,25)
               (or
                label_4
                ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,18-16,25)
                (Valid
                 ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(16,18-16,25)
                 (Prims.precedes
                  U_zero
                  U_zero
                  Prims.pos
                  Prims.pos
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                  x_f26957a7e62b271a8736230b1e9c83c1_0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Fermat.fst(14,2-16,25)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Fermat.fst(14,2-16,25)
                   (= @x3 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Fermat.fst(16,9-16,17)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.unit)
                      ;; def=FStar.Math.Fermat.fst(12,38-12,50); use=FStar.Math.Fermat.fst(16,9-16,17)
                      (=
                       (FStar.Math.Fermat.pow
                        (BoxInt 0)
                        (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                       (BoxInt 0)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(16,9-16,17)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(16,9-16,17)
                      (ApplyTT @x1 @x4)))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.5)))))
        :qid @query.2)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.Math.Fermat.pow_zero, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_91c6957de56a7fe0a004a0e60a5030ba (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,14-16,25); use=FStar.Math.Fermat.fst(13,0-16,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_kinding_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,14-16,25); use=FStar.Math.Fermat.fst(13,0-16,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(14,2-16,25)
      ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(14,2-16,25)
      (Valid
       ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(14,2-16,25)
       (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x2)))
    :qid refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named refinement_interpretation_Tm_refine_91c6957de56a7fe0a004a0e60a5030ba))
; haseq for Tm_refine_91c6957de56a7fe0a004a0e60a5030ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,14-16,25); use=FStar.Math.Fermat.fst(13,0-16,25)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0))))
    :qid haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))
  :named haseqTm_refine_91c6957de56a7fe0a004a0e60a5030ba))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(12,23-12,65); use=FStar.Math.Fermat.fst(13,8-13,16)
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
; Encoding query formula : forall (k: Prims.pos) (k: Prims.pos{k << k}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) k > 0 /\ k << k ==> k >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pow_zero’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Math.Fermat.fst(13,0-16,25); use=FStar.Math.Fermat.fst(13,0-16,25)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_91c6957de56a7fe0a004a0e60a5030ba @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Fermat.fst(13,8-13,16)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(13,8-13,16)
       ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(13,8-13,16)
       (Valid
        ;; def=FStar.Math.Fermat.fst(14,2-16,25); use=FStar.Math.Fermat.fst(13,8-13,16)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x1 @x0)))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(12,44-12,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(13,8-13,16)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.Math.Fermat.pow_zero, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; uu___0 : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_0 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_0 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Math.Fermat.pow_one (Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Math.Fermat.pow_one@tok () Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(18,13-21,24); use=FStar.Math.Fermat.fst(21,9-21,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,9-21,16)
      ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,9-21,16)
      (Valid
       ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,9-21,16)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
    :qid refinement_interpretation_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
  :named refinement_interpretation_Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
; haseq for Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_f5f57d8ef4838cc3ec62069af4f84caa))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.Math.Fermat.pow 1 _ == 1 ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (_ == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(_ = 0) ==>
;         (forall (b: Prims.int).
;             _ == b ==>
;             b - 1 >= 0 /\ b - 1 << _ /\
;             (forall (return_val: k: Prims.nat{k << _}).
;                 return_val == b - 1 ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.Math.Fermat.pow 1 (b - 1) == 1 ==> k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pow_one’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(19,18-21,24)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Fermat.fst(19,18-21,24)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Math.Fermat.fst(18,28-18,42); use=FStar.Math.Fermat.fst(19,18-21,24)
           (or
            label_2
            ;; def=FStar.Math.Fermat.fst(18,28-18,42); use=FStar.Math.Fermat.fst(19,18-21,24)
            (= (FStar.Math.Fermat.pow (BoxInt 1) x_bb4e1c9af0265270f8e7a5f250f730e2_0) (BoxInt 1))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(19,18-21,24)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(19,18-21,24)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(19,18-21,24)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(19,18-21,24)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Fermat.fst(19,18-21,24)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Fermat.fst(19,18-21,24)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Fermat.fst(19,18-21,24)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Fermat.fst(19,18-21,24)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Fermat.fst(19,18-21,24)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Fermat.fst(19,18-21,24)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Fermat.fst(19,18-21,24)
         (and
          (implies
           ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(19,18-21,24)
           (= x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Fermat.fst(19,18-21,24)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Fermat.fst(19,18-21,24)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Fermat.fst(19,18-21,24)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Fermat.fst(19,18-21,24)
           (not
            ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(19,18-21,24)
            (= x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 0)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Fermat.fst(19,18-21,24)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(19,18-21,24)
               (= x_bb4e1c9af0265270f8e7a5f250f730e2_0 @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Fermat.fst(19,18-21,24)
              (and
               ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(21,17-21,24)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(21,17-21,24)
                (>= (BoxInt_proj_0 (Prims.op_Subtraction @x2 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,17-21,24)
               (or
                label_4
                ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,17-21,24)
                (Valid
                 ;; def=FStar.Math.Fermat.fst(19,18-21,24); use=FStar.Math.Fermat.fst(21,17-21,24)
                 (Prims.precedes
                  U_zero
                  U_zero
                  Prims.nat
                  Prims.nat
                  (Prims.op_Subtraction @x2 (BoxInt 1))
                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Fermat.fst(19,18-21,24)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Tm_refine_f5f57d8ef4838cc3ec62069af4f84caa)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Fermat.fst(19,18-21,24)
                   (= @x3 (Prims.op_Subtraction @x2 (BoxInt 1))))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Fermat.fst(21,9-21,16)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.unit)
                      ;; def=FStar.Math.Fermat.fst(18,28-18,42); use=FStar.Math.Fermat.fst(21,9-21,16)
                      (=
                       (FStar.Math.Fermat.pow (BoxInt 1) (Prims.op_Subtraction @x2 (BoxInt 1)))
                       (BoxInt 1)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(21,9-21,16)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Fermat.fst(21,9-21,16)
                      (ApplyTT @x1 @x4)))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.5)))))
        :qid @query.2)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.Math.Fermat.pow_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; free var typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Addition @x0 @x1) Prims.int))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid typing_Prims.op_Addition))
  :named typing_Prims.op_Addition))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Fermat.fst(23,32-23,74); use=FStar.Math.Fermat.fst(23,32-23,37)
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
; Encoding query formula : forall (a: Prims.int) (k: Prims.nat) (m: Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) k + m >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Fermat.pow_plus’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.Math.Fermat.fst(23,0-23,74); use=FStar.Math.Fermat.fst(23,0-23,74)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(23,45-23,52)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Fermat.fst(23,45-23,52)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (FStar.Math.Fermat.pow_plus, 1)
; STATUS: unsat
