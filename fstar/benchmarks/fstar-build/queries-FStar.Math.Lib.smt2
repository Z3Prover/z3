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
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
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
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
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
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
; free var typing
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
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
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.Math.Lib.fst(20,37-20,66); use=FStar.Math.Lib.fst(20,37-20,42)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (b > 0 ==> b <> 0) /\
;   (forall (any_result: Prims.pos).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a / b == any_result ==>
;           (forall (any_result: Prims.int). b * (a / b) == any_result ==> b > 0 ==> b <> 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.lemma_div_def’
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
   ;; def=FStar.Math.Lib.fst(20,0-20,66); use=FStar.Math.Lib.fst(20,0-20,66)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(20,43-20,66)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(20,55-20,56)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(20,55-20,56)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(20,55-20,56)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(20,43-20,66)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(20,43-20,66)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(20,43-20,66)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.int)
              ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(20,43-20,66)
              (= (Prims.op_Division @x0 @x1) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(20,43-20,66)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(20,43-20,66)
                 (= (Prims.op_Star @x1 (Prims.op_Division @x0 @x1)) @x5)
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(20,64-20,65)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(20,64-20,65)
                (or
                 label_2
                 ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(20,64-20,65)
                 (not (= @x1 (BoxInt 0)))))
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

; QUERY ID: (FStar.Math.Lib.lemma_div_def, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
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
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a = b * (a / b) + a % b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_div_def’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(21,24-21,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(21,24-21,26)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(21,24-21,26)
               (=
                @x0
                (Prims.op_Addition
                 (Prims.op_Star @x1 (Prims.op_Division @x0 @x1))
                 (Prims.op_Modulus @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(21,24-21,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(21,24-21,26)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(21,24-21,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(21,24-21,26)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Math.Lib.lemma_div_def, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (c: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     a <= b /\ (forall (pure_result: Prims.unit). c * a <= c * b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_lemma’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Lib.fst(23,64-23,72); use=FStar.Math.Lib.fst(25,4-25,6)
          (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(25,4-25,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Lib.fst(24,53-24,69); use=FStar.Math.Lib.fst(25,4-25,6)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(24,53-24,69); use=FStar.Math.Lib.fst(25,4-25,6)
               (<= (BoxInt_proj_0 (Prims.op_Star @x2 @x0)) (BoxInt_proj_0 (Prims.op_Star @x2 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(25,4-25,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(25,4-25,6)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(25,4-25,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(25,4-25,6)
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

; QUERY ID: (FStar.Math.Lib.mul_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.nat) (c: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     c * a <= c * b /\ (forall (pure_result: Prims.unit). a <= b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_lemma'’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Lib.fst(27,65-27,81); use=FStar.Math.Lib.fst(29,4-29,6)
          (<= (BoxInt_proj_0 (Prims.op_Star @x2 @x0)) (BoxInt_proj_0 (Prims.op_Star @x2 @x1)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(29,4-29,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Lib.fst(28,52-28,60); use=FStar.Math.Lib.fst(29,4-29,6)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(28,52-28,60); use=FStar.Math.Lib.fst(29,4-29,6)
               (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(29,4-29,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(29,4-29,6)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(29,4-29,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(29,4-29,6)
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

; QUERY ID: (FStar.Math.Lib.mul_lemma', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.Math.Lib.fst(31,44-31,68); use=FStar.Math.Lib.fst(31,71-31,73)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos).
;   (forall (_: Prims.squash Prims.l_True). (* - Could not prove post-condition *) b > 0 ==> b <> 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). b * (a / b) <= a ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_div_lemma’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Math.Lib.fst(31,71-31,73); use=FStar.Math.Lib.fst(31,71-31,73)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(31,71-31,73)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(31,60-31,61)
          (or
           label_1
           ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(31,71-31,73)
           (not (= @x1 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(31,71-31,73)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.Math.Lib.fst(31,50-31,68); use=FStar.Math.Lib.fst(31,71-31,73)
               (or
                label_3
                ;; def=FStar.Math.Lib.fst(31,50-31,68); use=FStar.Math.Lib.fst(31,71-31,73)
                (<=
                 (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.op_Division @x0 @x1)))
                 (BoxInt_proj_0 @x0))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(31,71-31,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(31,71-31,73)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(31,71-31,73)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(31,71-31,73)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x2 @x3)))
            :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Lib.mul_div_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 (! ;; def=FStar.Math.Lib.fst(33,40-33,58); use=FStar.Math.Lib.fst(33,40-33,45)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) b > 0 ==> b <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.slash_decr_axiom’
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
   ;; def=FStar.Math.Lib.fst(33,0-33,58); use=FStar.Math.Lib.fst(33,0-33,58)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(33,51-33,52)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(33,51-33,52)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(33,51-33,52)
       (not (= @x1 (BoxInt 0)))))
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

; QUERY ID: (FStar.Math.Lib.slash_decr_axiom, 1)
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
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a / b <= a ==> p pure_result) ==>
;     (b > 0 ==> b >= 0) /\
;     (forall (any_result: Prims.pos).
;         b == any_result ==>
;         1 <= b /\
;         (forall (pure_result: Prims.unit).
;             a * 1 <= a * b ==>
;             (forall (pure_result: Prims.unit).
;                 b * (a / b) <= a ==>
;                 (b > 0 ==> b <> 0) /\
;                 (forall (any_result: Prims.pos).
;                     b == any_result ==>
;                     (forall (any_result: Prims.int).
;                         a / b == any_result ==>
;                         a / b >= 0 /\
;                         (forall (return_val: Prims.nat).
;                             return_val == a / b ==>
;                             a / b == return_val ==>
;                             b * (a / b) <= b * a /\
;                             (forall (pure_result: Prims.unit). a / b <= a ==> p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slash_decr_axiom’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(35,4-37,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.Math.Lib.fst(35,4-37,26)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.Math.Lib.fst(35,4-37,26)
               (<= (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(35,4-37,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(35,4-37,26)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(35,4-37,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(35,4-37,26)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(35,4-37,26)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(35,16-35,17)
           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(35,16-35,17)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(35,16-35,17)
            (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(35,4-37,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.Math.Lib.fst(23,31-34,24); use=FStar.Math.Lib.fst(35,4-37,26)
              (= @x1 @x3))
             ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Lib.fst(35,4-35,13)
             (and
              ;; def=FStar.Math.Lib.fst(23,64-23,72); use=FStar.Math.Lib.fst(35,4-35,13)
              (or
               label_4
               ;; def=FStar.Math.Lib.fst(23,64-23,72); use=FStar.Math.Lib.fst(35,4-35,13)
               (<= (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 @x1)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(35,4-35,13)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.unit)
                  ;; def=FStar.Math.Lib.fst(24,53-24,69); use=FStar.Math.Lib.fst(35,4-35,13)
                  (<=
                   (BoxInt_proj_0 (Prims.op_Star @x0 (BoxInt 1)))
                   (BoxInt_proj_0 (Prims.op_Star @x0 @x1))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(36,4-36,17)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.Math.Lib.fst(31,50-31,68); use=FStar.Math.Lib.fst(36,4-36,17)
                     (<=
                      (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.op_Division @x0 @x1)))
                      (BoxInt_proj_0 @x0)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(35,4-37,26)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(37,20-37,21)
                      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(37,20-37,21)
                      (or
                       label_5
                       ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(37,20-37,21)
                       (not (= @x1 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(35,4-37,26)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.pos)
                         ;; def=FStar.Math.Lib.fst(35,4-37,26); use=FStar.Math.Lib.fst(35,4-37,26)
                         (= @x1 @x6))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(35,4-37,26)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.int)
                            ;; def=FStar.Math.Lib.fst(27,26-37,22); use=FStar.Math.Lib.fst(37,4-37,22)
                            (= (Prims.op_Division @x0 @x1) @x7))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(35,4-37,26)
                           (and
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(37,15-37,22)
                            (or
                             label_6
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(37,15-37,22)
                             (>=
                              (BoxInt_proj_0 (Prims.op_Division @x0 @x1))
                              (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(35,4-37,26)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Prims.nat)
                                ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(35,4-37,26)
                                (= @x8 (Prims.op_Division @x0 @x1))
                                ;; def=FStar.Math.Lib.fst(27,24-37,22); use=FStar.Math.Lib.fst(35,4-37,26)
                                (= (Prims.op_Division @x0 @x1) @x8))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Lib.fst(37,4-37,14)
                               (and
                                ;; def=FStar.Math.Lib.fst(27,65-27,81); use=FStar.Math.Lib.fst(37,4-37,14)
                                (or
                                 label_7
                                 ;; def=FStar.Math.Lib.fst(27,65-27,81); use=FStar.Math.Lib.fst(37,4-37,14)
                                 (<=
                                  (BoxInt_proj_0 (Prims.op_Star @x1 (Prims.op_Division @x0 @x1)))
                                  (BoxInt_proj_0 (Prims.op_Star @x1 @x0))))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(37,4-37,14)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 Prims.unit)
                                    ;; def=FStar.Math.Lib.fst(28,52-28,60); use=FStar.Math.Lib.fst(37,4-37,14)
                                    (<=
                                     (BoxInt_proj_0 (Prims.op_Division @x0 @x1))
                                     (BoxInt_proj_0 @x0)))
                                   ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(37,4-37,14)
                                   (Valid
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(37,4-37,14)
                                    (ApplyTT @x2 @x9)))
                                  :qid @query.9))))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6))))
                   :qid @query.5)))
                :qid @query.4))))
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

; QUERY ID: (FStar.Math.Lib.slash_decr_axiom, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Subtraction (Term Term) Term)
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int) (c: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). a * (b - c) = a * b - a * c ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_mul_minus_distr_l’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(40,4-40,6)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Lib.fst(39,68-39,97); use=FStar.Math.Lib.fst(40,4-40,6)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(39,68-39,97); use=FStar.Math.Lib.fst(40,4-40,6)
               (=
                (Prims.op_Star @x0 (Prims.op_Subtraction @x1 @x2))
                (Prims.op_Subtraction (Prims.op_Star @x0 @x1) (Prims.op_Star @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(40,4-40,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(40,4-40,6)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(40,4-40,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(40,4-40,6)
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

; QUERY ID: (FStar.Math.Lib.lemma_mul_minus_distr_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos) (c: Prims.nat) (_: Prims.squash (a * b = c)).
;   (* - Could not prove post-condition *) b > 0 ==> b <> 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.slash_star_axiom’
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
   ;; def=FStar.Math.Lib.fst(44,0-46,24); use=FStar.Math.Lib.fst(44,0-46,24)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.pos)
       (HasType @x2 Prims.nat)
       (HasType
        @x3
        (Prims.squash (Prims.b2t (Prims.op_Equality Prims.int (Prims.op_Star @x0 @x1) @x2))))
       ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(46,21-46,22)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(46,21-46,22)
      (or
       label_1
       ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(46,21-46,22)
       (not (= @x1 (BoxInt 0)))))
     :qid @query)))
  :named @query))
(set-option :rlimit 15000000)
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

; QUERY ID: (FStar.Math.Lib.slash_star_axiom, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.nat) (b: Prims.pos) (c: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     a * b = c /\ (forall (pure_result: Prims.unit). a = c / b ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         c = b * (c / b) + c % b ==>
;         (b > 0 ==> b <> 0) /\
;         (forall (any_result: Prims.pos).
;             b == any_result ==>
;             (forall (any_result: Prims.int).
;                 c / b == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     b * (a - c / b) = b * a - b * (c / b) ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let slash_star_axiom’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos) (HasType @x2 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Lib.fst(45,12-45,23); use=FStar.Math.Lib.fst(48,2-49,35)
          (= (Prims.op_Star @x0 @x1) @x2)
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(48,2-49,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Math.Lib.fst(46,12-46,23); use=FStar.Math.Lib.fst(48,2-49,35)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(46,12-46,23); use=FStar.Math.Lib.fst(48,2-49,35)
               (= @x0 (Prims.op_Division @x2 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(48,2-49,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(48,2-49,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(48,2-49,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(48,2-49,35)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(48,2-48,15)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Math.Lib.fst(20,43-20,66); use=FStar.Math.Lib.fst(48,2-48,15)
             (=
              @x2
              (Prims.op_Addition
               (Prims.op_Star @x1 (Prims.op_Division @x2 @x1))
               (Prims.op_Modulus @x2 @x1))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(48,2-49,35)
            (and
             (implies
              ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(49,33-49,34)
              (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(49,33-49,34)
              (or
               label_3
               ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(49,33-49,34)
               (not (= @x1 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(48,2-49,35)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.pos)
                 ;; def=FStar.Math.Lib.fst(48,2-49,35); use=FStar.Math.Lib.fst(48,2-49,35)
                 (= @x1 @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(48,2-49,35)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.int)
                    ;; def=FStar.Math.Lib.fst(39,53-49,35); use=FStar.Math.Lib.fst(48,2-49,35)
                    (= (Prims.op_Division @x2 @x1) @x6))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(49,2-49,25)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.unit)
                       ;; def=FStar.Math.Lib.fst(39,68-39,97); use=FStar.Math.Lib.fst(49,2-49,25)
                       (=
                        (Prims.op_Star @x1 (Prims.op_Subtraction @x0 (Prims.op_Division @x2 @x1)))
                        (Prims.op_Subtraction
                         (Prims.op_Star @x1 @x0)
                         (Prims.op_Star @x1 (Prims.op_Division @x2 @x1)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(49,2-49,25)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(49,2-49,25)
                       (ApplyTT @x3 @x7)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
           :qid @query.3)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 15000000)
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

; QUERY ID: (FStar.Math.Lib.slash_star_axiom, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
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
; x : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
(declare-fun Tm_refine_fd149e19327432a79cf8e6b2f7225f8c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_fd149e19327432a79cf8e6b2f7225f8c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd149e19327432a79cf8e6b2f7225f8c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(52,11-54,41); use=FStar.Math.Lib.fst(52,11-54,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,2-54,41)
      ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,2-54,41)
      (Valid
       ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,2-54,41)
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
(declare-fun FStar.Math.Lib.log_2 (Term) Term)

; x: pos{x << x} -> nat
(declare-fun Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9 () Term)
; kinding_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9 (Tm_type U_zero))
  :named kinding_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(52,11-54,41); use=FStar.Math.Lib.fst(52,11-54,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
    :qid FStar.Math.Lib_pre_typing_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
  :named FStar.Math.Lib_pre_typing_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
; interpretation_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(52,11-54,41); use=FStar.Math.Lib.fst(52,11-54,41)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9)
     (and
      ;; def=FStar.Math.Lib.fst(52,11-54,41); use=FStar.Math.Lib.fst(52,11-54,41)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
         (HasType (ApplyTT @x0 @x1) Prims.nat))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
    :qid FStar.Math.Lib_interpretation_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
  :named FStar.Math.Lib_interpretation_Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
(declare-fun FStar.Math.Lib.log_2@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(53,8-53,13); use=FStar.Math.Lib.fst(53,8-53,13)
  (forall ((@x0 Term))
   (! (= (ApplyTT FStar.Math.Lib.log_2@tok @x0) (FStar.Math.Lib.log_2 @x0))
    :pattern ((ApplyTT FStar.Math.Lib.log_2@tok @x0))
    :qid token_correspondence_FStar.Math.Lib.log_2))
  :named token_correspondence_FStar.Math.Lib.log_2))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(53,8-53,13); use=FStar.Math.Lib.fst(53,8-53,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Math.Lib.log_2@tok Tm_arrow_0a40a8bf5c864575e4d86b365f247fa9))
     ;; def=FStar.Math.Lib.fst(53,8-53,13); use=FStar.Math.Lib.fst(53,8-53,13)
     (forall ((@x1 Term))
      (! (= (ApplyTT FStar.Math.Lib.log_2@tok @x1) (FStar.Math.Lib.log_2 @x1))
       :pattern ((FStar.Math.Lib.log_2 @x1))
       :qid function_token_typing_FStar.Math.Lib.log_2.1)))
    :pattern ((ApplyTT @x0 FStar.Math.Lib.log_2@tok))
    :qid function_token_typing_FStar.Math.Lib.log_2))
  :named function_token_typing_FStar.Math.Lib.log_2))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(53,8-53,13); use=FStar.Math.Lib.fst(53,8-53,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
     (HasType (FStar.Math.Lib.log_2 @x0) Prims.nat))
    :pattern ((FStar.Math.Lib.log_2 @x0))
    :qid typing_FStar.Math.Lib.log_2))
  :named typing_FStar.Math.Lib.log_2))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (k: Prims.pure_post Prims.nat).
;   (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)} k x) ==>
;   x >= 2 == true ==>
;   x / 2 > 0 /\ x / 2 << x /\
;   (forall (return_val: x: Prims.pos{x << x}).
;       return_val == x / 2 ==>
;       (forall (any_result: Prims.nat).
;           FStar.Math.Lib.log_2 (x / 2) == any_result ==>
;           (forall (return_val: Prims.nat).
;               return_val == FStar.Math.Lib.log_2 (x / 2) ==>
;               FStar.Math.Lib.log_2 (x / 2) == return_val ==>
;               (forall (any_result: Prims.int).
;                   1 + FStar.Math.Lib.log_2 (x / 2) == any_result ==>
;                   1 + FStar.Math.Lib.log_2 (x / 2) >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec log_2’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.nat))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(54,2-54,41)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(54,2-54,41)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(54,2-54,41)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=FStar.Math.Lib.fst(54,5-54,11); use=FStar.Math.Lib.fst(54,5-54,11)
       (=
        (Prims.op_GreaterThanOrEqual x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2))
        (BoxBool true)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(54,2-54,41)
      (and
       ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(54,27-54,34)
       (or
        label_1
        ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(54,27-54,34)
        (>
         (BoxInt_proj_0 (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2)))
         (BoxInt_proj_0 (BoxInt 0))))
       ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,27-54,34)
       (or
        label_2
        ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,27-54,34)
        (Valid
         ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,27-54,34)
         (Prims.precedes
          U_zero
          U_zero
          Prims.pos
          Prims.pos
          (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2))
          x_f26957a7e62b271a8736230b1e9c83c1_0)))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(54,2-54,41)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_fd149e19327432a79cf8e6b2f7225f8c)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(54,2-54,41)
           (= @x1 (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(54,2-54,41)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.nat)
              ;; def=FStar.Math.Lib.fst(52,24-54,34); use=FStar.Math.Lib.fst(54,21-54,34)
              (=
               (FStar.Math.Lib.log_2
                (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2)))
               @x2))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(54,2-54,41)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(54,2-54,41)
                 (=
                  @x3
                  (FStar.Math.Lib.log_2
                   (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2))))
                 ;; def=FStar.Math.Lib.fst(54,2-54,41); use=FStar.Math.Lib.fst(54,2-54,41)
                 (=
                  (FStar.Math.Lib.log_2
                   (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2)))
                  @x3))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(54,2-54,41)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.int)
                    ;; def=FStar.Math.Lib.fst(52,24-54,34); use=FStar.Math.Lib.fst(54,2-54,41)
                    (=
                     (Prims.op_Addition
                      (BoxInt 1)
                      (FStar.Math.Lib.log_2
                       (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2))))
                     @x4))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(54,17-54,34)
                   (or
                    label_3
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(54,17-54,34)
                    (>=
                     (BoxInt_proj_0
                      (Prims.op_Addition
                       (BoxInt 1)
                       (FStar.Math.Lib.log_2
                        (Prims.op_Division x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 2)))))
                     (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.5)))
               :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Math.Lib.log_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(push) ;; push{1
; x : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_0 () Term)
; binder_x_ae567c2fb75be05905677af440075565_0
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_0 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_0))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_1 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_1 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1))
(declare-fun Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
  :named refinement_kinding_Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
      ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
      (or
       ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(59,2-61,27)
       (Valid
        ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(59,2-61,27)
        (Prims.precedes U_zero U_zero Prims.int Prims.int @x2 x_ae567c2fb75be05905677af440075565_0))
       ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
       (and
        ;; def=FStar.Math.Lib.fst(57,11-58,14); use=FStar.Math.Lib.fst(57,11-58,14)
        (Valid
         ;; def=FStar.Math.Lib.fst(57,11-58,14); use=FStar.Math.Lib.fst(57,11-58,14)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.int
          Prims.int
          @x2
          x_ae567c2fb75be05905677af440075565_0))
        ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(59,2-61,27)
        (Valid
         ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(59,2-61,27)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 x_bb4e1c9af0265270f8e7a5f250f730e2_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x2)))
    :qid refinement_interpretation_Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
  :named refinement_interpretation_Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
; haseq for Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x0))))
    :qid haseqTm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
  :named haseqTm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0))
(declare-fun FStar.Math.Lib.powx (Term Term) Term)

; x: int -> n: nat{x << x \/ x === x /\ n << n} -> int
(declare-fun Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b () Term)
; kinding_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b (Tm_type U_zero))
  :named kinding_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
    :qid FStar.Math.Lib_pre_typing_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
  :named FStar.Math.Lib_pre_typing_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
; interpretation_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b)
     (and
      ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b.1))
      (IsTotFun @x0)
      ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(57,11-61,27)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
    :qid FStar.Math.Lib_interpretation_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
  :named FStar.Math.Lib_interpretation_Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
(declare-fun FStar.Math.Lib.powx@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.Math.Lib.powx@tok @x0) @x1) (FStar.Math.Lib.powx @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.Math.Lib.powx@tok @x0) @x1))
    :qid token_correspondence_FStar.Math.Lib.powx))
  :named token_correspondence_FStar.Math.Lib.powx))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Math.Lib.powx@tok Tm_arrow_8fba61cfc7280f5ec668e6ebc89f870b))
     ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.Math.Lib.powx@tok @x1) @x2) (FStar.Math.Lib.powx @x1 @x2))
       :pattern ((FStar.Math.Lib.powx @x1 @x2))
       :qid function_token_typing_FStar.Math.Lib.powx.1)))
    :pattern ((ApplyTT @x0 FStar.Math.Lib.powx@tok))
    :qid function_token_typing_FStar.Math.Lib.powx))
  :named function_token_typing_FStar.Math.Lib.powx))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 (Tm_refine_be0b50b2b9c2ef1815b63b1392c2f2f0 @x0)))
     (HasType (FStar.Math.Lib.powx @x0 @x1) Prims.int))
    :pattern ((FStar.Math.Lib.powx @x0 @x1))
    :qid typing_FStar.Math.Lib.powx))
  :named typing_FStar.Math.Lib.powx))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.int).
;   (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(n = 0) ==> (forall (b: Prims.int). n == b ==> b - 1 >= 0 /\ (x << x \/ b - 1 << n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec powx’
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
       (HasType @x0 (Prims.pure_post U_zero Prims.int))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(59,2-61,27)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(59,2-61,27)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(59,2-61,27)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(59,2-61,27)
       (not
        ;; def=FStar.Math.Lib.fst(58,15-60,5); use=FStar.Math.Lib.fst(59,8-60,5)
        (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(59,2-61,27)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.int)
          ;; def=FStar.Math.Lib.fst(58,15-61,5); use=FStar.Math.Lib.fst(59,8-61,5)
          (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x1))
         ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(61,20-61,27)
          (or
           label_1
           ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(61,20-61,27)
           (>= (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Math.Lib.fst(57,11-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
          (or
           label_2
           ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
           (Valid
            ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
            (Prims.precedes
             U_zero
             U_zero
             Prims.int
             Prims.int
             x_ae567c2fb75be05905677af440075565_0
             x_ae567c2fb75be05905677af440075565_0))
           ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
           (Valid
            ;; def=FStar.Math.Lib.fst(59,2-61,27); use=FStar.Math.Lib.fst(61,20-61,27)
            (Prims.precedes
             U_zero
             U_zero
             Prims.nat
             Prims.nat
             (Prims.op_Subtraction @x1 (BoxInt 1))
             x_bb4e1c9af0265270f8e7a5f250f730e2_1)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.Math.Lib.powx, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Minus (Term) Term)
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
; free var typing
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5b706f1316bc4c0722dc2171363a324f (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,12-65,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,12-65,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(64,30-64,48); use=FStar.Math.Lib.fst(65,12-65,36)
      (implies
       ;; def=FStar.Math.Lib.fst(64,31-64,37); use=FStar.Math.Lib.fst(65,12-65,36)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(65,12-65,36)
       (= @x1 @x2))
      ;; def=FStar.Math.Lib.fst(64,52-64,70); use=FStar.Math.Lib.fst(65,12-65,36)
      (implies
       ;; def=FStar.Math.Lib.fst(64,53-64,58); use=FStar.Math.Lib.fst(65,12-65,36)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(65,12-65,36)
       (= @x1 (Prims.op_Minus @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2)))
    :qid refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; haseq for Tm_refine_5b706f1316bc4c0722dc2171363a324f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,12-65,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0))))
    :qid haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))

; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (y: Prims.int{(x >= 0 ==> y = x) /\ (x < 0 ==> y = - x)})).
;     (forall (x: y: Prims.int{(x >= 0 ==> y = x) /\ (x < 0 ==> y = - x)}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (x >= 0 == true ==> x < 0 ==> x = - x) /\
;     (~(x >= 0 = true) ==> (forall (b: Prims.bool). x >= 0 == b ==> x >= 0 ==> - x = x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let abs’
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
      (HasType @x0 Prims.int)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(65,12-65,36)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(65,12-65,36)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(65,12-65,36)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(65,12-65,36)
         (and
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(65,15-65,21); use=FStar.Math.Lib.fst(65,15-65,21)
            (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) (BoxBool true))
            ;; def=FStar.Math.Lib.fst(64,53-64,58); use=FStar.Math.Lib.fst(65,27-65,28)
            (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(65,27-65,28)
           (or
            label_1
            ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(65,27-65,28)
            (= @x0 (Prims.op_Minus @x0))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(65,12-65,36)
           (not
            ;; def=FStar.Math.Lib.fst(65,15-65,21); use=FStar.Math.Lib.fst(65,15-65,21)
            (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(65,12-65,36)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Math.Lib.fst(65,15-65,36); use=FStar.Math.Lib.fst(65,15-65,36)
               (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) @x2)
               ;; def=FStar.Math.Lib.fst(64,31-64,37); use=FStar.Math.Lib.fst(65,34-65,36)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(65,34-65,36)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(65,34-65,36)
               (= (Prims.op_Minus @x0) @x0)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.Math.Lib.abs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(68,31-68,81); use=FStar.Math.Lib.fst(69,14-69,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))
  :named refinement_kinding_Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(68,31-68,81); use=FStar.Math.Lib.fst(69,14-69,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(68,39-68,57); use=FStar.Math.Lib.fst(69,14-69,37)
      (implies
       ;; def=FStar.Math.Lib.fst(68,40-68,46); use=FStar.Math.Lib.fst(69,14-69,37)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.Math.Lib.fst(68,51-68,56); use=FStar.Math.Lib.fst(69,14-69,37)
       (= @x1 @x2))
      ;; def=FStar.Math.Lib.fst(68,61-68,78); use=FStar.Math.Lib.fst(69,14-69,37)
      (implies
       ;; def=FStar.Math.Lib.fst(68,62-68,67); use=FStar.Math.Lib.fst(69,14-69,37)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.Math.Lib.fst(68,72-68,77); use=FStar.Math.Lib.fst(69,14-69,37)
       (= @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))
  :named refinement_interpretation_Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))
; haseq for Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(68,31-68,81); use=FStar.Math.Lib.fst(69,14-69,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x0 @x1))))
    :qid haseqTm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))
  :named haseqTm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c))

; Encoding query formula : forall (x: Prims.int) (y: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (z: Prims.int{(x >= y ==> z = x) /\ (x < y ==> z = y)})).
;     (forall (x: z: Prims.int{(x >= y ==> z = x) /\ (x < y ==> z = y)}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (x >= y == true ==> x < y ==> x = y) /\
;     (~(x >= y = true) ==> (forall (b: Prims.bool). x >= y == b ==> x >= y ==> y = x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let max’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (Tm_refine_3b1de445e68d5a7cbfc9e637b6d5fe5c @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(69,14-69,37)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(69,14-69,37)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(69,14-69,37)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(69,14-69,37)
         (and
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(69,17-69,23); use=FStar.Math.Lib.fst(69,17-69,23)
            (= (Prims.op_GreaterThanOrEqual @x0 @x1) (BoxBool true))
            ;; def=FStar.Math.Lib.fst(68,62-68,67); use=FStar.Math.Lib.fst(69,29-69,30)
            (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
           ;; def=FStar.Math.Lib.fst(68,72-68,77); use=FStar.Math.Lib.fst(69,29-69,30)
           (or
            label_1
            ;; def=FStar.Math.Lib.fst(68,72-68,77); use=FStar.Math.Lib.fst(69,29-69,30)
            (= @x0 @x1)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(69,14-69,37)
           (not
            ;; def=FStar.Math.Lib.fst(69,17-69,23); use=FStar.Math.Lib.fst(69,17-69,23)
            (= (Prims.op_GreaterThanOrEqual @x0 @x1) (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(69,14-69,37)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.bool)
               ;; def=FStar.Math.Lib.fst(69,17-69,37); use=FStar.Math.Lib.fst(69,17-69,37)
               (= (Prims.op_GreaterThanOrEqual @x0 @x1) @x3)
               ;; def=FStar.Math.Lib.fst(68,40-68,46); use=FStar.Math.Lib.fst(69,36-69,37)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
              ;; def=FStar.Math.Lib.fst(68,51-68,56); use=FStar.Math.Lib.fst(69,36-69,37)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(68,51-68,56); use=FStar.Math.Lib.fst(69,36-69,37)
               (= @x1 @x0)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.Math.Lib.max, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_75a39246caf92bd7ba0c54b533ac97ba (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(72,31-72,81); use=FStar.Math.Lib.fst(73,14-73,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75a39246caf92bd7ba0c54b533ac97ba))
  :named refinement_kinding_Tm_refine_75a39246caf92bd7ba0c54b533ac97ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(72,31-72,81); use=FStar.Math.Lib.fst(73,14-73,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(72,39-72,57); use=FStar.Math.Lib.fst(73,14-73,37)
      (implies
       ;; def=FStar.Math.Lib.fst(72,40-72,46); use=FStar.Math.Lib.fst(73,14-73,37)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.Math.Lib.fst(72,51-72,56); use=FStar.Math.Lib.fst(73,14-73,37)
       (= @x1 @x3))
      ;; def=FStar.Math.Lib.fst(72,61-72,78); use=FStar.Math.Lib.fst(73,14-73,37)
      (implies
       ;; def=FStar.Math.Lib.fst(72,62-72,67); use=FStar.Math.Lib.fst(73,14-73,37)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.Math.Lib.fst(72,72-72,77); use=FStar.Math.Lib.fst(73,14-73,37)
       (= @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_75a39246caf92bd7ba0c54b533ac97ba))
  :named refinement_interpretation_Tm_refine_75a39246caf92bd7ba0c54b533ac97ba))
; haseq for Tm_refine_75a39246caf92bd7ba0c54b533ac97ba
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(72,31-72,81); use=FStar.Math.Lib.fst(73,14-73,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x0 @x1))))
    :qid haseqTm_refine_75a39246caf92bd7ba0c54b533ac97ba))
  :named haseqTm_refine_75a39246caf92bd7ba0c54b533ac97ba))

; Encoding query formula : forall (x: Prims.int) (y: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (z: Prims.int{(x >= y ==> z = y) /\ (x < y ==> z = x)})).
;     (forall (x: z: Prims.int{(x >= y ==> z = y) /\ (x < y ==> z = x)}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (x >= y == true ==> x < y ==> y = x) /\
;     (~(x >= y = true) ==> (forall (b: Prims.bool). x >= y == b ==> x >= y ==> x = y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let min’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (Tm_refine_75a39246caf92bd7ba0c54b533ac97ba @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(73,14-73,37)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(73,14-73,37)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(73,14-73,37)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(73,14-73,37)
         (and
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(73,17-73,23); use=FStar.Math.Lib.fst(73,17-73,23)
            (= (Prims.op_GreaterThanOrEqual @x0 @x1) (BoxBool true))
            ;; def=FStar.Math.Lib.fst(72,62-72,67); use=FStar.Math.Lib.fst(73,29-73,30)
            (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
           ;; def=FStar.Math.Lib.fst(72,72-72,77); use=FStar.Math.Lib.fst(73,29-73,30)
           (or
            label_1
            ;; def=FStar.Math.Lib.fst(72,72-72,77); use=FStar.Math.Lib.fst(73,29-73,30)
            (= @x1 @x0)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(73,14-73,37)
           (not
            ;; def=FStar.Math.Lib.fst(73,17-73,23); use=FStar.Math.Lib.fst(73,17-73,23)
            (= (Prims.op_GreaterThanOrEqual @x0 @x1) (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(73,14-73,37)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.bool)
               ;; def=FStar.Math.Lib.fst(73,17-73,37); use=FStar.Math.Lib.fst(73,17-73,37)
               (= (Prims.op_GreaterThanOrEqual @x0 @x1) @x3)
               ;; def=FStar.Math.Lib.fst(72,40-72,46); use=FStar.Math.Lib.fst(73,36-73,37)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
              ;; def=FStar.Math.Lib.fst(72,51-72,56); use=FStar.Math.Lib.fst(73,36-73,37)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(72,51-72,56); use=FStar.Math.Lib.fst(73,36-73,37)
               (= @x0 @x1)))
             :qid @query.3)))))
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

; QUERY ID: (FStar.Math.Lib.min, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_LessThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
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
(declare-fun Tm_refine_2a75ac9e9041407930877285ccf479d9 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(76,31-76,80); use=FStar.Math.Lib.fst(78,2-84,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2a75ac9e9041407930877285ccf479d9))
  :named refinement_kinding_Tm_refine_2a75ac9e9041407930877285ccf479d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(76,31-76,80); use=FStar.Math.Lib.fst(78,2-84,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(76,38-76,55); use=FStar.Math.Lib.fst(78,2-84,12)
      (implies
       ;; def=FStar.Math.Lib.fst(76,39-76,44); use=FStar.Math.Lib.fst(78,2-84,12)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(78,2-84,12)
       (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=FStar.Math.Lib.fst(76,59-76,78); use=FStar.Math.Lib.fst(78,2-84,12)
      (implies
       ;; def=FStar.Math.Lib.fst(76,60-76,66); use=FStar.Math.Lib.fst(78,2-84,12)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(78,2-84,12)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x2)))
    :qid refinement_interpretation_Tm_refine_2a75ac9e9041407930877285ccf479d9))
  :named refinement_interpretation_Tm_refine_2a75ac9e9041407930877285ccf479d9))
; haseq for Tm_refine_2a75ac9e9041407930877285ccf479d9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(76,31-76,80); use=FStar.Math.Lib.fst(78,2-84,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0))))
    :qid haseqTm_refine_2a75ac9e9041407930877285ccf479d9))
  :named haseqTm_refine_2a75ac9e9041407930877285ccf479d9))



; Encoding query formula : forall (a: Prims.int) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (c: Prims.int{(a < 0 ==> c < 0) /\ (a >= 0 ==> c >= 0)})).
;     (forall (x: c: Prims.int{(a < 0 ==> c < 0) /\ (a >= 0 ==> c >= 0)}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (a < 0 == true ==>
;       - a >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == - a ==>
;           (forall (pure_result: Prims.unit).
;               (- a) / b <= - a ==>
;               (b > 0 ==> b <> 0) /\
;               (forall (any_result: Prims.pos).
;                   b == any_result ==>
;                   (forall (any_result: Prims.int).
;                       a % b == any_result ==>
;                       (forall (any_result: Prims.bool).
;                           a % b = 0 == any_result ==>
;                           (forall (k:
;                               Prims.pure_post (c:
;                                   Prims.int{(a < 0 ==> c < 0) /\ (a >= 0 ==> c >= 0)})).
;                               (forall (x: c: Prims.int{(a < 0 ==> c < 0) /\ (a >= 0 ==> c >= 0)}).
;                                   {:pattern Prims.guard_free (k x)}
;                                   k x) ==>
;                               (a % b = 0 == true ==>
;                                 (b > 0 ==> b <> 0) /\
;                                 (forall (any_result: Prims.pos).
;                                     b == any_result ==>
;                                     (forall (any_result: Prims.int).
;                                         a / b == any_result ==>
;                                         (forall (any_result: Prims.int).
;                                             - a / b == any_result ==>
;                                             (forall (any_result: Prims.int).
;                                                 - - a / b == any_result ==>
;                                                 (a < 0 ==> - - a / b < 0) /\
;                                                 (a >= 0 ==> - - a / b >= 0)))))) /\
;                               (~(a % b = 0 = true) ==>
;                                 (forall (b: Prims.bool).
;                                     a % b = 0 == b ==>
;                                     (b > 0 ==> b <> 0) /\
;                                     (forall (any_result: Prims.pos).
;                                         b == any_result ==>
;                                         (forall (any_result: Prims.int).
;                                             a / b == any_result ==>
;                                             (forall (any_result: Prims.int).
;                                                 - a / b == any_result ==>
;                                                 (forall (any_result: Prims.int).
;                                                     - - a / b == any_result ==>
;                                                     (forall (any_result: Prims.int).
;                                                         - - a / b - 1 == any_result ==>
;                                                         (a < 0 ==> - - a / b - 1 < 0) /\
;                                                         (a >= 0 ==> - - a / b - 1 >= 0))))))))))))))
;     ) /\
;     (~(a < 0 = true) ==>
;       (forall (b: Prims.bool).
;           a < 0 == b ==>
;           (b > 0 ==> b <> 0) /\
;           (forall (any_result: Prims.pos).
;               b == any_result ==>
;               (forall (any_result: Prims.int).
;                   a / b == any_result ==> (a < 0 ==> a / b < 0) /\ (a >= 0 ==> a / b >= 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(78,2-84,12)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(78,2-84,12)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(78,2-84,12)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(78,2-84,12)
         (and
          (implies
           ;; def=FStar.Math.Lib.fst(78,5-78,10); use=FStar.Math.Lib.fst(78,5-78,10)
           (= (Prims.op_LessThan @x0 (BoxInt 0)) (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(78,2-84,12)
           (and
            ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(80,21-80,25)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(80,21-80,25)
             (>= (BoxInt_proj_0 (Prims.op_Minus @x0)) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(78,2-84,12)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(78,2-84,12)
                (= @x3 (Prims.op_Minus @x0)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(80,4-80,20)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.unit)
                   ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.Math.Lib.fst(80,4-80,20)
                   (<=
                    (BoxInt_proj_0 (Prims.op_Division (Prims.op_Minus @x0) @x1))
                    (BoxInt_proj_0 (Prims.op_Minus @x0))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(78,2-84,12)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(81,11-81,12)
                    (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(81,11-81,12)
                    (or
                     label_2
                     ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(81,11-81,12)
                     (not (= @x1 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.pos)
                       ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                       (= @x1 @x5))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.int)
                          ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                          (= (Prims.op_Modulus @x0 @x1) @x6))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 Prims.bool)
                             ;; def=FStar.Math.Lib.fst(81,7-81,16); use=FStar.Math.Lib.fst(81,7-81,16)
                             (=
                              (Prims.op_Equality Prims.int (Prims.op_Modulus @x0 @x1) (BoxInt 0))
                              @x7))
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x8
                                 (Prims.pure_post
                                  U_zero
                                  (Tm_refine_2a75ac9e9041407930877285ccf479d9 @x0)))
                                ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(78,2-84,12)
                                (forall ((@x9 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(78,2-84,12)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(78,2-84,12)
                                   (ApplyTT @x8 @x9))
                                  :pattern ((ApplyTT @x8 @x9))
                                  :qid @query.9)))
                               ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(78,2-84,12)
                               (and
                                (implies
                                 ;; def=FStar.Math.Lib.fst(81,7-81,16); use=FStar.Math.Lib.fst(81,7-81,16)
                                 (=
                                  (Prims.op_Equality Prims.int (Prims.op_Modulus @x0 @x1) (BoxInt 0))
                                  (BoxBool true))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(78,2-84,12)
                                 (and
                                  (implies
                                   ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(81,30-81,31)
                                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                   ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(81,30-81,31)
                                   (or
                                    label_3
                                    ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(81,30-81,31)
                                    (not (= @x1 (BoxInt 0)))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 Prims.pos)
                                      ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                      (= @x1 @x9))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (and
                                         (HasType @x10 Prims.int)
                                         ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                         (= (Prims.op_Division @x0 @x1) @x10))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 Prims.int)
                                            ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                            (= (Prims.op_Minus (Prims.op_Division @x0 @x1)) @x11))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType @x12 Prims.int)
                                               ;; def=FStar.Math.Lib.fst(76,31-81,32); use=FStar.Math.Lib.fst(78,2-84,12)
                                               (=
                                                (Prims.op_Minus
                                                 (Prims.op_Minus (Prims.op_Division @x0 @x1)))
                                                @x12))
                                              ;; def=FStar.Math.Lib.fst(76,38-76,78); use=FStar.Math.Lib.fst(81,22-81,32)
                                              (and
                                               (implies
                                                ;; def=FStar.Math.Lib.fst(76,39-76,44); use=FStar.Math.Lib.fst(81,22-81,32)
                                                (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                                ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(81,22-81,32)
                                                (or
                                                 label_4
                                                 ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(81,22-81,32)
                                                 (<
                                                  (BoxInt_proj_0
                                                   (Prims.op_Minus
                                                    (Prims.op_Minus (Prims.op_Division @x0 @x1))))
                                                  (BoxInt_proj_0 (BoxInt 0)))))
                                               (implies
                                                ;; def=FStar.Math.Lib.fst(76,60-76,66); use=FStar.Math.Lib.fst(81,22-81,32)
                                                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                                ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(81,22-81,32)
                                                (or
                                                 label_5
                                                 ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(81,22-81,32)
                                                 (>=
                                                  (BoxInt_proj_0
                                                   (Prims.op_Minus
                                                    (Prims.op_Minus (Prims.op_Division @x0 @x1))))
                                                  (BoxInt_proj_0 (BoxInt 0)))))))
                                             :qid @query.13)))
                                          :qid @query.12)))
                                       :qid @query.11)))
                                    :qid @query.10))))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(78,2-84,12)
                                 (not
                                  ;; def=FStar.Math.Lib.fst(81,7-81,16); use=FStar.Math.Lib.fst(81,7-81,16)
                                  (=
                                   (Prims.op_Equality
                                    Prims.int
                                    (Prims.op_Modulus @x0 @x1)
                                    (BoxInt 0))
                                   (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(78,2-84,12)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType @x9 Prims.bool)
                                     ;; def=FStar.Math.Lib.fst(81,7-82,23); use=FStar.Math.Lib.fst(81,7-82,23)
                                     (=
                                      (Prims.op_Equality
                                       Prims.int
                                       (Prims.op_Modulus @x0 @x1)
                                       (BoxInt 0))
                                      @x9))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(78,2-84,12)
                                    (and
                                     (implies
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(82,17-82,18)
                                      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(82,17-82,18)
                                      (or
                                       label_6
                                       ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(82,17-82,18)
                                       (not (= @x1 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (and
                                         (HasType @x10 Prims.pos)
                                         ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                         (= @x1 @x10))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 Prims.int)
                                            ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                            (= (Prims.op_Division @x0 @x1) @x11))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType @x12 Prims.int)
                                               ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                               (= (Prims.op_Minus (Prims.op_Division @x0 @x1)) @x12))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                              (forall ((@x13 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x13 Prims.int)
                                                  ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                                                  (=
                                                   (Prims.op_Minus
                                                    (Prims.op_Minus (Prims.op_Division @x0 @x1)))
                                                   @x13))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x14 Prims.int)
                                                     ;; def=FStar.Math.Lib.fst(76,31-82,23); use=FStar.Math.Lib.fst(78,2-84,12)
                                                     (=
                                                      (Prims.op_Subtraction
                                                       (Prims.op_Minus
                                                        (Prims.op_Minus (Prims.op_Division @x0 @x1)))
                                                       (BoxInt 1))
                                                      @x14))
                                                    ;; def=FStar.Math.Lib.fst(76,38-76,78); use=FStar.Math.Lib.fst(82,9-82,23)
                                                    (and
                                                     (implies
                                                      ;; def=FStar.Math.Lib.fst(76,39-76,44); use=FStar.Math.Lib.fst(82,9-82,23)
                                                      (<
                                                       (BoxInt_proj_0 @x0)
                                                       (BoxInt_proj_0 (BoxInt 0)))
                                                      ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(82,9-82,23)
                                                      (or
                                                       label_7
                                                       ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(82,9-82,23)
                                                       (<
                                                        (BoxInt_proj_0
                                                         (Prims.op_Subtraction
                                                          (Prims.op_Minus
                                                           (Prims.op_Minus
                                                            (Prims.op_Division @x0 @x1)))
                                                          (BoxInt 1)))
                                                        (BoxInt_proj_0 (BoxInt 0)))))
                                                     (implies
                                                      ;; def=FStar.Math.Lib.fst(76,60-76,66); use=FStar.Math.Lib.fst(82,9-82,23)
                                                      (>=
                                                       (BoxInt_proj_0 @x0)
                                                       (BoxInt_proj_0 (BoxInt 0)))
                                                      ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(82,9-82,23)
                                                      (or
                                                       label_8
                                                       ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(82,9-82,23)
                                                       (>=
                                                        (BoxInt_proj_0
                                                         (Prims.op_Subtraction
                                                          (Prims.op_Minus
                                                           (Prims.op_Minus
                                                            (Prims.op_Division @x0 @x1)))
                                                          (BoxInt 1)))
                                                        (BoxInt_proj_0 (BoxInt 0)))))))
                                                   :qid @query.19)))
                                                :qid @query.18)))
                                             :qid @query.17)))
                                          :qid @query.16)))
                                       :qid @query.15))))
                                   :qid @query.14)))))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5))))
                 :qid @query.4)))
              :qid @query.3))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(78,2-84,12)
           (not
            ;; def=FStar.Math.Lib.fst(78,5-78,10); use=FStar.Math.Lib.fst(78,5-78,10)
            (= (Prims.op_LessThan @x0 (BoxInt 0)) (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(78,2-84,12)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.bool)
               ;; def=FStar.Math.Lib.fst(78,5-84,12); use=FStar.Math.Lib.fst(78,5-84,12)
               (= (Prims.op_LessThan @x0 (BoxInt 0)) @x3))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(78,2-84,12)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(84,11-84,12)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(84,11-84,12)
                (or
                 label_9
                 ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(84,11-84,12)
                 (not (= @x1 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.pos)
                   ;; def=FStar.Math.Lib.fst(78,2-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                   (= @x1 @x4))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(78,2-84,12)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.int)
                      ;; def=FStar.Math.Lib.fst(76,31-84,12); use=FStar.Math.Lib.fst(78,2-84,12)
                      (= (Prims.op_Division @x0 @x1) @x5))
                     ;; def=FStar.Math.Lib.fst(76,38-76,78); use=FStar.Math.Lib.fst(84,7-84,12)
                     (and
                      (implies
                       ;; def=FStar.Math.Lib.fst(76,39-76,44); use=FStar.Math.Lib.fst(84,7-84,12)
                       (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(84,7-84,12)
                       (or
                        label_10
                        ;; def=FStar.Math.Lib.fst(76,49-76,54); use=FStar.Math.Lib.fst(84,7-84,12)
                        (< (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
                      (implies
                       ;; def=FStar.Math.Lib.fst(76,60-76,66); use=FStar.Math.Lib.fst(84,7-84,12)
                       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(84,7-84,12)
                       (or
                        label_11
                        ;; def=FStar.Math.Lib.fst(76,71-76,77); use=FStar.Math.Lib.fst(84,7-84,12)
                        (>= (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))))
                    :qid @query.22)))
                 :qid @query.21))))
             :qid @query.20)))))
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

; QUERY ID: (FStar.Math.Lib.div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (q: Prims.int).
;     (a >= 0 ==> b > 0 ==> b <> 0) /\ ((a >= 0 ==> q = a / b) ==> a < 0 ==> b > 0 ==> b <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.div_non_eucl’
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
   ;; def=FStar.Math.Lib.fst(87,0-88,72); use=FStar.Math.Lib.fst(87,0-88,72)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=FStar.Math.Lib.fst(87,20-88,72); use=FStar.Math.Lib.fst(87,20-88,72)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.int)
         ;; def=FStar.Math.Lib.fst(87,27-88,49); use=FStar.Math.Lib.fst(88,14-88,66)
         (and
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(88,16-88,22)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(88,35-88,36)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(88,35-88,36)
           (or
            label_1
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(88,35-88,36)
            (not (= @x1 (BoxInt 0)))))
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(88,14-88,38); use=FStar.Math.Lib.fst(88,14-88,38)
            (implies
             ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(88,16-88,22)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(88,27-88,36)
             (= @x2 (Prims.op_Division @x0 @x1)))
            ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(88,44-88,49)
            (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(88,65-88,66)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(88,65-88,66)
           (or
            label_2
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(88,65-88,66)
            (not (= @x1 (BoxInt 0)))))))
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

; QUERY ID: (FStar.Math.Lib.div_non_eucl, 1)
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
(declare-fun Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(90,2-91,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named refinement_kinding_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(90,2-91,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(88,14-88,38); use=FStar.Math.Lib.fst(90,2-91,12)
      (implies
       ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(90,2-91,12)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(90,2-91,12)
       (= @x1 (Prims.op_Division @x2 @x3)))
      ;; def=FStar.Math.Lib.fst(88,42-88,69); use=FStar.Math.Lib.fst(90,2-91,12)
      (implies
       ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(90,2-91,12)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(90,2-91,12)
       (= @x1 (Prims.op_Minus (Prims.op_Division (Prims.op_Minus @x2) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named refinement_interpretation_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
; haseq for Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(90,2-91,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1))))
    :qid haseqTm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named haseqTm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))

; Encoding query formula : forall (a: Prims.int) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   (forall (q: Prims.int).
;       (a >= 0 ==> b > 0 ==> b <> 0) /\ ((a >= 0 ==> q = a / b) ==> a < 0 ==> b > 0 ==> b <> 0)) /\
;   (forall (k: Prims.pure_post (q: Prims.int{(a >= 0 ==> q = a / b) /\ (a < 0 ==> q = - (- a) / b)}))
;     .
;       (forall (x: q: Prims.int{(a >= 0 ==> q = a / b) /\ (a < 0 ==> q = - (- a) / b)}).
;           {:pattern Prims.guard_free (k x)}
;           k x) ==>
;       (a < 0 == true ==>
;         (b > 0 ==> b <> 0) /\
;         (forall (any_result: Prims.pos).
;             b == any_result ==>
;             (forall (any_result: Prims.int).
;                 (0 - a) / b == any_result ==>
;                 (forall (any_result: Prims.int).
;                     0 - (0 - a) / b == any_result ==>
;                     (a >= 0 ==> 0 - (0 - a) / b = a / b) /\
;                     (a < 0 ==> 0 - (0 - a) / b = - (- a) / b))))) /\
;       (~(a < 0 = true) ==>
;         (forall (b: Prims.bool).
;             a < 0 == b ==>
;             (b > 0 ==> b <> 0) /\
;             (forall (any_result: Prims.pos).
;                 b == any_result ==>
;                 (forall (any_result: Prims.int).
;                     a / b == any_result ==> a < 0 ==> a / b = - (- a) / b)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_non_eucl’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(90,2-91,12)
      (and
       ;; def=FStar.Math.Lib.fst(90,2-91,12); use=FStar.Math.Lib.fst(90,2-91,12)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Prims.int)
          ;; def=FStar.Math.Lib.fst(88,14-89,20); use=FStar.Math.Lib.fst(90,2-91,12)
          (and
           (implies
            (and
             ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(90,2-91,12)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(90,2-91,12)
             (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(89,19-89,20)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(90,2-91,12)
             (not (= @x1 (BoxInt 0)))))
           (implies
            (and
             ;; def=FStar.Math.Lib.fst(88,14-88,38); use=FStar.Math.Lib.fst(90,2-91,12)
             (implies
              ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(90,2-91,12)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(90,2-91,12)
              (= @x2 (Prims.op_Division @x0 @x1)))
             ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(90,2-91,12)
             (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(90,2-91,12)
             (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(89,19-89,20)
            (or
             label_2
             ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(90,2-91,12)
             (not (= @x1 (BoxInt 0)))))))
         :qid @query.1))
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType
            @x2
            (Prims.pure_post U_zero (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1)))
           ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(90,2-91,12)
           (forall ((@x3 Term))
            (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(90,2-91,12)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(90,2-91,12)
              (ApplyTT @x2 @x3))
             :pattern ((ApplyTT @x2 @x3))
             :qid @query.3)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(90,2-91,12)
          (and
           (implies
            ;; def=FStar.Math.Lib.fst(90,5-90,10); use=FStar.Math.Lib.fst(90,5-90,10)
            (= (Prims.op_LessThan @x0 (BoxInt 0)) (BoxBool true))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(90,2-91,12)
            (and
             (implies
              ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(90,31-90,32)
              (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(90,31-90,32)
              (or
               label_3
               ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(90,31-90,32)
               (not (= @x1 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(90,2-91,12)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.pos)
                 ;; def=FStar.Math.Lib.fst(90,2-91,12); use=FStar.Math.Lib.fst(90,2-91,12)
                 (= @x1 @x3))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(90,2-91,12)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.int)
                    ;; def=FStar.Math.Lib.fst(90,2-91,12); use=FStar.Math.Lib.fst(90,2-91,12)
                    (= (Prims.op_Division (Prims.op_Subtraction (BoxInt 0) @x0) @x1) @x4))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(90,2-91,12)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.int)
                       ;; def=FStar.Math.Lib.fst(88,6-90,33); use=FStar.Math.Lib.fst(90,2-91,12)
                       (=
                        (Prims.op_Subtraction
                         (BoxInt 0)
                         (Prims.op_Division (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
                        @x5))
                      ;; def=FStar.Math.Lib.fst(88,14-88,69); use=FStar.Math.Lib.fst(90,16-90,33)
                      (and
                       (implies
                        ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(90,16-90,33)
                        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(90,16-90,33)
                        (or
                         label_4
                         ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(90,16-90,33)
                         (=
                          (Prims.op_Subtraction
                           (BoxInt 0)
                           (Prims.op_Division (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
                          (Prims.op_Division @x0 @x1))))
                       (implies
                        ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(90,16-90,33)
                        (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(90,16-90,33)
                        (or
                         label_5
                         ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(90,16-90,33)
                         (=
                          (Prims.op_Subtraction
                           (BoxInt 0)
                           (Prims.op_Division (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
                          (Prims.op_Minus (Prims.op_Division (Prims.op_Minus @x0) @x1)))))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(90,2-91,12)
            (not
             ;; def=FStar.Math.Lib.fst(90,5-90,10); use=FStar.Math.Lib.fst(90,5-90,10)
             (= (Prims.op_LessThan @x0 (BoxInt 0)) (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(90,2-91,12)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.bool)
                ;; def=FStar.Math.Lib.fst(90,5-91,12); use=FStar.Math.Lib.fst(90,5-91,12)
                (= (Prims.op_LessThan @x0 (BoxInt 0)) @x3))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(90,2-91,12)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(91,11-91,12)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(91,11-91,12)
                 (or
                  label_6
                  ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(91,11-91,12)
                  (not (= @x1 (BoxInt 0)))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(90,2-91,12)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 Prims.pos)
                    ;; def=FStar.Math.Lib.fst(90,2-91,12); use=FStar.Math.Lib.fst(90,2-91,12)
                    (= @x1 @x4))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(90,2-91,12)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Prims.int)
                       ;; def=FStar.Math.Lib.fst(88,6-91,12); use=FStar.Math.Lib.fst(90,2-91,12)
                       (= (Prims.op_Division @x0 @x1) @x5)
                       ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(91,7-91,12)
                       (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(91,7-91,12)
                      (or
                       label_7
                       ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(91,7-91,12)
                       (=
                        (Prims.op_Division @x0 @x1)
                        (Prims.op_Minus (Prims.op_Division (Prims.op_Minus @x0) @x1)))))
                     :qid @query.9)))
                  :qid @query.8))))
              :qid @query.7)))))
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

; QUERY ID: (FStar.Math.Lib.div_non_eucl, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Lib.div_non_eucl (Term Term) Term)
(declare-fun Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 (Term Term) Term)
; Equation for FStar.Math.Lib.div_non_eucl
;;; Fact-ids: Name FStar.Math.Lib.div_non_eucl; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(89,4-89,16); use=FStar.Math.Lib.fst(89,4-89,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Math.Lib.div_non_eucl @x0 @x1)
     (let ((@lb2 (Prims.op_LessThan @x0 (BoxInt 0))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Subtraction
        (BoxInt 0)
        (Prims.op_Division (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
       (Prims.op_Division @x0 @x1))))
    :pattern ((FStar.Math.Lib.div_non_eucl @x0 @x1))
    :qid equation_FStar.Math.Lib.div_non_eucl))
  :named equation_FStar.Math.Lib.div_non_eucl))
; haseq for Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837
;;; Fact-ids: Name FStar.Math.Lib.div_non_eucl; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(89,4-89,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1))))
    :qid haseqTm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named haseqTm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Lib.div_non_eucl; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(89,4-89,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(88,14-88,38); use=FStar.Math.Lib.fst(89,4-89,16)
      (implies
       ;; def=FStar.Math.Lib.fst(88,16-88,22); use=FStar.Math.Lib.fst(89,4-89,16)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(88,27-88,36); use=FStar.Math.Lib.fst(89,4-89,16)
       (= @x1 (Prims.op_Division @x2 @x3)))
      ;; def=FStar.Math.Lib.fst(88,42-88,69); use=FStar.Math.Lib.fst(89,4-89,16)
      (implies
       ;; def=FStar.Math.Lib.fst(88,44-88,49); use=FStar.Math.Lib.fst(89,4-89,16)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(88,54-88,67); use=FStar.Math.Lib.fst(89,4-89,16)
       (= @x1 (Prims.op_Minus (Prims.op_Division (Prims.op_Minus @x2) @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named refinement_interpretation_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Lib.div_non_eucl; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(88,6-88,72); use=FStar.Math.Lib.fst(89,4-89,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
  :named refinement_kinding_Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837))
; free var typing
;;; Fact-ids: Name FStar.Math.Lib.div_non_eucl; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(89,4-89,16); use=FStar.Math.Lib.fst(89,4-89,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType
      (FStar.Math.Lib.div_non_eucl @x0 @x1)
      (Tm_refine_0ffeb4b35eb66c9dc7f43d49d6f24837 @x0 @x1)))
    :pattern ((FStar.Math.Lib.div_non_eucl @x0 @x1))
    :qid typing_FStar.Math.Lib.div_non_eucl))
  :named typing_FStar.Math.Lib.div_non_eucl))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(107,2-108,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named refinement_kinding_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(107,2-108,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(107,2-108,23)
      (= @x1 (Prims.op_Subtraction @x2 (Prims.op_Star (FStar.Math.Lib.div_non_eucl @x2 @x3) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named refinement_interpretation_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
; haseq for Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(107,2-108,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1))))
    :qid haseqTm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named haseqTm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))

; Encoding query formula : forall (v: Prims.int) (p: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (res: Prims.int{res = v - FStar.Math.Lib.div_non_eucl v p * p})).
;     (forall (x: res: Prims.int{res = v - FStar.Math.Lib.div_non_eucl v p * p}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (v >= 0 == true ==>
;       (p > 0 ==> p <> 0) /\
;       (forall (any_result: Prims.pos).
;           p == any_result ==>
;           (forall (any_result: Prims.int).
;               v % p == any_result ==> v % p = v - FStar.Math.Lib.div_non_eucl v p * p))) /\
;     (~(v >= 0 = true) ==>
;       (forall (b: Prims.bool).
;           v >= 0 == b ==>
;           (p > 0 ==> p <> 0) /\
;           (forall (any_result: Prims.pos).
;               p == any_result ==>
;               (forall (any_result: Prims.int).
;                   (0 - v) % p == any_result ==>
;                   (forall (any_result: Prims.int).
;                       0 - (0 - v) % p == any_result ==>
;                       0 - (0 - v) % p = v - FStar.Math.Lib.div_non_eucl v p * p)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let signed_modulo’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Math.Lib.fst(107,2-108,23)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(107,2-108,23)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(107,2-108,23)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(107,2-108,23)
         (and
          (implies
           ;; def=FStar.Math.Lib.fst(107,5-107,11); use=FStar.Math.Lib.fst(107,5-107,11)
           (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(107,2-108,23)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(107,21-107,22)
             (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(107,21-107,22)
             (or
              label_1
              ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(107,21-107,22)
              (not (= @x1 (BoxInt 0)))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(107,2-108,23)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 Prims.pos)
                ;; def=FStar.Math.Lib.fst(107,2-108,23); use=FStar.Math.Lib.fst(107,2-108,23)
                (= @x1 @x3))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(107,2-108,23)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.int)
                   ;; def=FStar.Math.Lib.fst(105,41-107,22); use=FStar.Math.Lib.fst(107,2-108,23)
                   (= (Prims.op_Modulus @x0 @x1) @x4))
                  ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(107,17-107,22)
                  (or
                   label_2
                   ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(107,17-107,22)
                   (=
                    (Prims.op_Modulus @x0 @x1)
                    (Prims.op_Subtraction
                     @x0
                     (Prims.op_Star (FStar.Math.Lib.div_non_eucl @x0 @x1) @x1)))))
                 :qid @query.4)))
              :qid @query.3))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(107,2-108,23)
           (not
            ;; def=FStar.Math.Lib.fst(107,5-107,11); use=FStar.Math.Lib.fst(107,5-107,11)
            (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(107,2-108,23)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.bool)
               ;; def=FStar.Math.Lib.fst(107,5-108,23); use=FStar.Math.Lib.fst(107,5-108,23)
               (= (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)) @x3))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(107,2-108,23)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(108,21-108,22)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(108,21-108,22)
                (or
                 label_3
                 ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(108,21-108,22)
                 (not (= @x1 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(107,2-108,23)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.pos)
                   ;; def=FStar.Math.Lib.fst(107,2-108,23); use=FStar.Math.Lib.fst(107,2-108,23)
                   (= @x1 @x4))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(107,2-108,23)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.int)
                      ;; def=FStar.Math.Lib.fst(107,2-108,23); use=FStar.Math.Lib.fst(107,2-108,23)
                      (= (Prims.op_Modulus (Prims.op_Subtraction (BoxInt 0) @x0) @x1) @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(107,2-108,23)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.int)
                         ;; def=FStar.Math.Lib.fst(105,41-108,23); use=FStar.Math.Lib.fst(107,2-108,23)
                         (=
                          (Prims.op_Subtraction
                           (BoxInt 0)
                           (Prims.op_Modulus (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
                          @x6))
                        ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(108,7-108,23)
                        (or
                         label_4
                         ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(108,7-108,23)
                         (=
                          (Prims.op_Subtraction
                           (BoxInt 0)
                           (Prims.op_Modulus (Prims.op_Subtraction (BoxInt 0) @x0) @x1))
                          (Prims.op_Subtraction
                           @x0
                           (Prims.op_Star (FStar.Math.Lib.div_non_eucl @x0 @x1) @x1)))))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6))))
             :qid @query.5)))))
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

; QUERY ID: (FStar.Math.Lib.signed_modulo, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (p: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (res: Prims.int).
;     (a >= 0 ==> p > 0 ==> p <> 0) /\ ((a >= 0 ==> res = a % p) ==> a < 0 ==> p > 0 ==> p <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.op_Plus_Percent’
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
   ;; def=FStar.Math.Lib.fst(110,0-111,76); use=FStar.Math.Lib.fst(110,0-111,76)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=FStar.Math.Lib.fst(110,24-111,76); use=FStar.Math.Lib.fst(110,24-111,76)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Prims.int)
         ;; def=FStar.Math.Lib.fst(110,31-111,50); use=FStar.Math.Lib.fst(111,16-111,71)
         (and
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(111,17-111,23); use=FStar.Math.Lib.fst(111,17-111,23)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(111,38-111,39)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(111,38-111,39)
           (or
            label_1
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(111,38-111,39)
            (not (= @x1 (BoxInt 0)))))
          (implies
           (and
            ;; def=FStar.Math.Lib.fst(111,16-111,40); use=FStar.Math.Lib.fst(111,16-111,40)
            (implies
             ;; def=FStar.Math.Lib.fst(111,17-111,23); use=FStar.Math.Lib.fst(111,17-111,23)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.Math.Lib.fst(111,28-111,39); use=FStar.Math.Lib.fst(111,28-111,39)
             (= @x2 (Prims.op_Modulus @x0 @x1)))
            ;; def=FStar.Math.Lib.fst(111,45-111,50); use=FStar.Math.Lib.fst(111,45-111,50)
            (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.Math.Lib.fst(111,70-111,71)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(111,70-111,71)
           (or
            label_2
            ;; def=Prims.fst(648,22-648,28); use=FStar.Math.Lib.fst(111,70-111,71)
            (not (= @x1 (BoxInt 0)))))))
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

; QUERY ID: (FStar.Math.Lib.op_Plus_Percent, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Lib.signed_modulo (Term Term) Term)
(declare-fun Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 (Term Term) Term)
; Equation for FStar.Math.Lib.signed_modulo
;;; Fact-ids: Name FStar.Math.Lib.signed_modulo; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(106,4-106,17); use=FStar.Math.Lib.fst(106,4-106,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Math.Lib.signed_modulo @x0 @x1)
     (let ((@lb2 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Modulus @x0 @x1)
       (Prims.op_Subtraction (BoxInt 0) (Prims.op_Modulus (Prims.op_Subtraction (BoxInt 0) @x0) @x1)))))
    :pattern ((FStar.Math.Lib.signed_modulo @x0 @x1))
    :qid equation_FStar.Math.Lib.signed_modulo))
  :named equation_FStar.Math.Lib.signed_modulo))
; haseq for Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3
;;; Fact-ids: Name FStar.Math.Lib.signed_modulo; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(106,4-106,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1))))
    :qid haseqTm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named haseqTm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Lib.signed_modulo; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(106,4-106,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(106,4-106,17)
      (= @x1 (Prims.op_Subtraction @x2 (Prims.op_Star (FStar.Math.Lib.div_non_eucl @x2 @x3) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named refinement_interpretation_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Lib.signed_modulo; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(105,41-105,88); use=FStar.Math.Lib.fst(106,4-106,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
  :named refinement_kinding_Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3))
; free var typing
;;; Fact-ids: Name FStar.Math.Lib.signed_modulo; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(106,4-106,17); use=FStar.Math.Lib.fst(106,4-106,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType
      (FStar.Math.Lib.signed_modulo @x0 @x1)
      (Tm_refine_dba152d9cdc2cfdd9bd9f70e74f584f3 @x0 @x1)))
    :pattern ((FStar.Math.Lib.signed_modulo @x0 @x1))
    :qid typing_FStar.Math.Lib.signed_modulo))
  :named typing_FStar.Math.Lib.signed_modulo))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (p: Prims.pos).
;   (* - Could not prove post-condition *)
;   FStar.Math.Lib.signed_modulo a p = a - FStar.Math.Lib.div_non_eucl a p * p ==>
;   (a >= 0 ==> FStar.Math.Lib.signed_modulo a p = a % p) /\
;   (a < 0 ==> FStar.Math.Lib.signed_modulo a p = - (- a) % p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Plus_Percent’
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
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.pos)
       ;; def=FStar.Math.Lib.fst(105,51-105,85); use=FStar.Math.Lib.fst(112,26-112,43)
       (=
        (FStar.Math.Lib.signed_modulo @x0 @x1)
        (Prims.op_Subtraction @x0 (Prims.op_Star (FStar.Math.Lib.div_non_eucl @x0 @x1) @x1))))
      ;; def=FStar.Math.Lib.fst(111,16-111,73); use=FStar.Math.Lib.fst(112,26-112,43)
      (and
       (implies
        ;; def=FStar.Math.Lib.fst(111,17-111,23); use=FStar.Math.Lib.fst(112,26-112,43)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Math.Lib.fst(111,28-111,39); use=FStar.Math.Lib.fst(112,26-112,43)
        (or
         label_1
         ;; def=FStar.Math.Lib.fst(111,28-111,39); use=FStar.Math.Lib.fst(112,26-112,43)
         (= (FStar.Math.Lib.signed_modulo @x0 @x1) (Prims.op_Modulus @x0 @x1))))
       (implies
        ;; def=FStar.Math.Lib.fst(111,45-111,50); use=FStar.Math.Lib.fst(112,26-112,43)
        (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Math.Lib.fst(111,55-111,72); use=FStar.Math.Lib.fst(112,26-112,43)
        (or
         label_2
         ;; def=FStar.Math.Lib.fst(111,55-111,72); use=FStar.Math.Lib.fst(112,26-112,43)
         (=
          (FStar.Math.Lib.signed_modulo @x0 @x1)
          (Prims.op_Minus (Prims.op_Modulus (Prims.op_Minus @x0) @x1)))))))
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

; QUERY ID: (FStar.Math.Lib.op_Plus_Percent, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Lib.powx (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Math.Lib.powx.fuel_instrumented (Fuel Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Math.Lib.powx; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Math.Lib.powx @x0 @x1) (FStar.Math.Lib.powx.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.Math.Lib.powx @x0 @x1))
    :qid @fuel_correspondence_FStar.Math.Lib.powx.fuel_instrumented))
  :named @fuel_correspondence_FStar.Math.Lib.powx.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Math.Lib.powx; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Math.Lib.powx.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.Math.Lib.powx.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.Math.Lib.powx.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.Math.Lib.powx.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Math.Lib.powx.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Math.Lib.powx
;;; Fact-ids: Name FStar.Math.Lib.powx; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.int) (HasType @x2 Prims.nat))
     (=
      (FStar.Math.Lib.powx.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (= @lb3 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         @x1
         (FStar.Math.Lib.powx.fuel_instrumented @u0 @x1 (Prims.op_Subtraction @lb3 (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.Math.Lib.powx.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.Math.Lib.powx.fuel_instrumented))
  :named equation_with_fuel_FStar.Math.Lib.powx.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Math.Lib.powx; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.int) (HasType @x2 Prims.nat))
     (HasType (FStar.Math.Lib.powx.fuel_instrumented @u0 @x1 @x2) Prims.int))
    :pattern ((FStar.Math.Lib.powx.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.Math.Lib.powx.fuel_instrumented))
  :named token_correspondence_FStar.Math.Lib.powx.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Math.Lib.powx; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(58,8-58,12); use=FStar.Math.Lib.fst(58,8-58,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.Math.Lib.powx @x0 @x1) Prims.int))
    :pattern ((FStar.Math.Lib.powx @x0 @x1))
    :qid typing_FStar.Math.Lib.powx))
  :named typing_FStar.Math.Lib.powx))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Math.Lib.powx a 1 = a ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let powx_lemma1’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(118,20-118,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Math.Lib.fst(117,32-117,46); use=FStar.Math.Lib.fst(118,20-118,22)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(117,32-117,46); use=FStar.Math.Lib.fst(118,20-118,22)
               (= (FStar.Math.Lib.powx @x0 (BoxInt 1)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(118,20-118,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(118,20-118,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(118,20-118,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(118,20-118,22)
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

; QUERY ID: (FStar.Math.Lib.powx_lemma1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 (! ;; def=FStar.Math.Lib.fst(120,44-121,40); use=FStar.Math.Lib.fst(120,44-120,49)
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
; Encoding query formula : forall (x: Prims.int) (n: Prims.nat) (m: Prims.nat) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n + m >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Math.Lib.powx_lemma2’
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
   ;; def=FStar.Math.Lib.fst(120,0-121,40); use=FStar.Math.Lib.fst(120,0-121,40)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(121,32-121,39)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(121,32-121,39)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Math.Lib.powx_lemma2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; x : Prims.int (Prims.int)
(declare-fun x_ae567c2fb75be05905677af440075565_0 () Term)
; binder_x_ae567c2fb75be05905677af440075565_0
;;; Fact-ids: 
(assert
 (! (HasType x_ae567c2fb75be05905677af440075565_0 Prims.int)
  :named binder_x_ae567c2fb75be05905677af440075565_0))
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_1 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_1 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_1))
; m : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_2 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_2 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Math.Lib.powx_lemma2 (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Math.Lib.powx_lemma2@tok () Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0ebc341c171db9893da891aa7dc3efe5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(123,26-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ebc341c171db9893da891aa7dc3efe5))
  :named refinement_kinding_Tm_refine_0ebc341c171db9893da891aa7dc3efe5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(123,26-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Math.Lib.fst(122,27-126,63)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Math.Lib.fst(122,27-126,63)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Math.Lib.fst(123,32-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
           (=
            (Prims.op_Star (Prims.op_Star @x2 @x3) @x4)
            (Prims.op_Star @x2 (Prims.op_Star @x3 @x4))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Math.Lib.fst(122,27-126,63)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Math.Lib.fst(122,27-126,63)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_0ebc341c171db9893da891aa7dc3efe5.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0ebc341c171db9893da891aa7dc3efe5))
  :named refinement_interpretation_Tm_refine_0ebc341c171db9893da891aa7dc3efe5))
; haseq for Tm_refine_0ebc341c171db9893da891aa7dc3efe5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(123,26-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x0 @x1 @x2))))
    :qid haseqTm_refine_0ebc341c171db9893da891aa7dc3efe5))
  :named haseqTm_refine_0ebc341c171db9893da891aa7dc3efe5))
; x: int -> y: int -> z: int -> Lemma (ensures x * y * z == x * (y * z))
(declare-fun Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c () Term)
; kinding_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c (Tm_type U_zero))
  :named kinding_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(123,19-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
    :qid FStar.Math.Lib_pre_typing_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
  :named FStar.Math.Lib_pre_typing_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
; interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(123,19-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c)
     (and
      ;; def=FStar.Math.Lib.fst(123,19-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_0ebc341c171db9893da891aa7dc3efe5 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c.1))
      (IsTotFun @x0)
      ;; def=FStar.Math.Lib.fst(123,19-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c.2))
      ;; def=FStar.Math.Lib.fst(123,19-123,52); use=FStar.Math.Lib.fst(122,27-126,63)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Math.Lib_interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
    :qid FStar.Math.Lib_interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
  :named FStar.Math.Lib_interpretation_Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Math.Lib.powx x n * FStar.Math.Lib.powx x m = FStar.Math.Lib.powx x (n + m) ==>
;       p pure_result) ==>
;   (forall (x: Prims.int) (y: Prims.int) (z: Prims.int).
;       (* - Could not prove post-condition *)
;       forall (p: Prims.pure_post Prims.unit).
;         (forall (pure_result: Prims.unit). x * y * z == x * (y * z) ==> p pure_result) ==>
;         (forall (any_result: Prims.unit). p any_result)) /\
;   (forall (any_result:
;       (x: Prims.int -> y: Prims.int -> z: Prims.int
;           -> FStar.Pervasives.Lemma (ensures x * y * z == x * (y * z))))
;       (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (n == 0 ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(n = 0) ==>
;         (forall (b: Prims.int).
;             n == b ==>
;             n - 1 >= 0 /\
;             (forall (return_val: Prims.nat).
;                 return_val == n - 1 ==>
;                 (x << x \/ (n - 1 << n \/ n - 1 === n /\ m << m)) /\
;                 (forall (any_result: Prims.nat).
;                     m == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.Math.Lib.powx x (n - 1) * FStar.Math.Lib.powx x m =
;                         FStar.Math.Lib.powx x (n - 1 + m) ==>
;                         n - 1 >= 0 /\
;                         (forall (return_val: Prims.nat).
;                             return_val == n - 1 ==>
;                             (forall (any_result: Prims.int).
;                                 FStar.Math.Lib.powx x (n - 1) == any_result ==>
;                                 (forall (pure_result: Prims.unit).
;                                     x * FStar.Math.Lib.powx x (n - 1) * FStar.Math.Lib.powx x m ==
;                                     x * (FStar.Math.Lib.powx x (n - 1) * FStar.Math.Lib.powx x m) ==>
;                                     k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec powx_lemma2’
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
   ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(122,27-126,63)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Math.Lib.fst(121,2-121,40); use=FStar.Math.Lib.fst(122,27-126,63)
           (or
            label_2
            ;; def=FStar.Math.Lib.fst(121,2-121,40); use=FStar.Math.Lib.fst(122,27-126,63)
            (=
             (Prims.op_Star
              (FStar.Math.Lib.powx
               x_ae567c2fb75be05905677af440075565_0
               x_bb4e1c9af0265270f8e7a5f250f730e2_1)
              (FStar.Math.Lib.powx
               x_ae567c2fb75be05905677af440075565_0
               x_bb4e1c9af0265270f8e7a5f250f730e2_2))
             (FStar.Math.Lib.powx
              x_ae567c2fb75be05905677af440075565_0
              (Prims.op_Addition
               x_bb4e1c9af0265270f8e7a5f250f730e2_1
               x_bb4e1c9af0265270f8e7a5f250f730e2_2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(122,27-126,63)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(122,27-126,63)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(122,27-126,63)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(122,27-126,63)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(122,27-126,63)
      (and
       ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
       (forall ((@x1 Term) (@x2 Term) (@x3 Term))
        (! (implies
          (and (HasType @x1 Prims.int) (HasType @x2 Prims.int) (HasType @x3 Prims.int))
          ;; def=Prims.fst(373,4-373,44); use=FStar.Math.Lib.fst(122,27-126,63)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(123,55-123,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (or label_3 (HasType @x5 Prims.unit))
                  ;; def=FStar.Math.Lib.fst(123,32-123,52); use=FStar.Math.Lib.fst(123,55-123,57)
                  (or
                   label_4
                   ;; def=FStar.Math.Lib.fst(123,32-123,52); use=FStar.Math.Lib.fst(123,55-123,57)
                   (=
                    (Prims.op_Star (Prims.op_Star @x1 @x2) @x3)
                    (Prims.op_Star @x1 (Prims.op_Star @x2 @x3)))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(123,55-123,57)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(123,55-123,57)
                  (ApplyTT @x4 @x5)))
                :pattern
                 (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(123,55-123,57)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(123,55-123,57)
                   (ApplyTT @x4 @x5)))
                :qid @query.4)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                 (ApplyTT @x4 @x5)))
               :qid @query.5)))
            :qid @query.3)))
         :qid @query.2))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 Tm_arrow_6bb1fa87555d744cfd8e77bf936fb30c)
          ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Lib.fst(122,27-126,63)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.pure_post U_zero Prims.unit))
              ;; def=Prims.fst(368,4-368,99); use=FStar.Math.Lib.fst(122,27-126,63)
              (forall ((@x3 Term))
               (! (implies
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Lib.fst(122,27-126,63)
                 (Valid
                  ;; def=Prims.fst(368,75-368,81); use=FStar.Math.Lib.fst(122,27-126,63)
                  (ApplyTT @x0 @x3))
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(122,27-126,63)
                 (Valid
                  ;; def=Prims.fst(368,86-368,89); use=FStar.Math.Lib.fst(122,27-126,63)
                  (ApplyTT @x2 @x3)))
                :weight 0
                :pattern ((ApplyTT @x2 @x3))
                :qid @query.8)))
             ;; def=Prims.fst(355,2-355,39); use=FStar.Math.Lib.fst(122,27-126,63)
             (and
              (implies
               ;; def=FStar.Math.Lib.fst(122,22-125,5); use=FStar.Math.Lib.fst(124,8-125,5)
               (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 Prims.unit)
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                  (Valid
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                   (ApplyTT @x2 @x3)))
                 :qid @query.9)))
              (implies
               ;; def=Prims.fst(355,19-355,21); use=FStar.Math.Lib.fst(122,27-126,63)
               (not
                ;; def=FStar.Math.Lib.fst(122,22-125,5); use=FStar.Math.Lib.fst(124,8-125,5)
                (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 0)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Math.Lib.fst(122,27-126,63)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.int)
                   ;; def=FStar.Math.Lib.fst(122,22-126,5); use=FStar.Math.Lib.fst(124,8-126,5)
                   (= x_bb4e1c9af0265270f8e7a5f250f730e2_1 @x3))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(122,27-126,63)
                  (and
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(126,23-126,28)
                   (or
                    label_5
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(126,23-126,28)
                    (>=
                     (BoxInt_proj_0
                      (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1)))
                     (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(122,27-126,63)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.nat)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(122,27-126,63)
                       (= @x4 (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(122,27-126,63)
                      (and
                       ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                       (or
                        label_6
                        ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                        (Valid
                         ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.int
                          Prims.int
                          x_ae567c2fb75be05905677af440075565_0
                          x_ae567c2fb75be05905677af440075565_0))
                        ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                        (Valid
                         ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1))
                          x_bb4e1c9af0265270f8e7a5f250f730e2_1))
                        ;; def=FStar.Math.Lib.fst(120,26-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                        (and
                         ;; def=FStar.Math.Lib.fst(120,26-122,23); use=FStar.Math.Lib.fst(126,29-126,30)
                         (Valid
                          ;; def=FStar.Math.Lib.fst(120,26-122,23); use=FStar.Math.Lib.fst(126,29-126,30)
                          (Prims.op_Equals_Equals_Equals
                           U_zero
                           Prims.nat
                           Prims.nat
                           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_1 (BoxInt 1))
                           x_bb4e1c9af0265270f8e7a5f250f730e2_1))
                         ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                         (Valid
                          ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(126,29-126,30)
                          (Prims.precedes
                           U_zero
                           U_zero
                           Prims.nat
                           Prims.nat
                           x_bb4e1c9af0265270f8e7a5f250f730e2_2
                           x_bb4e1c9af0265270f8e7a5f250f730e2_2))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.nat)
                           ;; def=FStar.Math.Lib.fst(120,35-122,25); use=FStar.Math.Lib.fst(122,27-126,63)
                           (= x_bb4e1c9af0265270f8e7a5f250f730e2_2 @x5))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(126,9-126,20)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.unit)
                              ;; def=FStar.Math.Lib.fst(121,2-121,40); use=FStar.Math.Lib.fst(126,9-126,20)
                              (=
                               (Prims.op_Star
                                (FStar.Math.Lib.powx
                                 x_ae567c2fb75be05905677af440075565_0
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                  (BoxInt 1)))
                                (FStar.Math.Lib.powx
                                 x_ae567c2fb75be05905677af440075565_0
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                               (FStar.Math.Lib.powx
                                x_ae567c2fb75be05905677af440075565_0
                                (Prims.op_Addition
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                  (BoxInt 1))
                                 x_bb4e1c9af0265270f8e7a5f250f730e2_2))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(122,27-126,63)
                             (and
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(126,46-126,51)
                              (or
                               label_7
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(126,46-126,51)
                               (>=
                                (BoxInt_proj_0
                                 (Prims.op_Subtraction
                                  x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                  (BoxInt 1)))
                                (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(122,27-126,63)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 Prims.nat)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(122,27-126,63)
                                  (=
                                   @x7
                                   (Prims.op_Subtraction
                                    x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                    (BoxInt 1))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Math.Lib.fst(122,27-126,63)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.int)
                                     ;; def=FStar.Math.Lib.fst(123,13-126,52); use=FStar.Math.Lib.fst(123,13-126,52)
                                     (=
                                      (FStar.Math.Lib.powx
                                       x_ae567c2fb75be05905677af440075565_0
                                       (Prims.op_Subtraction
                                        x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                        (BoxInt 1)))
                                      @x8))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(126,32-126,35)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.unit)
                                        ;; def=FStar.Math.Lib.fst(123,32-123,52); use=FStar.Math.Lib.fst(126,32-126,35)
                                        (=
                                         (Prims.op_Star
                                          (Prims.op_Star
                                           x_ae567c2fb75be05905677af440075565_0
                                           (FStar.Math.Lib.powx
                                            x_ae567c2fb75be05905677af440075565_0
                                            (Prims.op_Subtraction
                                             x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                             (BoxInt 1))))
                                          (FStar.Math.Lib.powx
                                           x_ae567c2fb75be05905677af440075565_0
                                           x_bb4e1c9af0265270f8e7a5f250f730e2_2))
                                         (Prims.op_Star
                                          x_ae567c2fb75be05905677af440075565_0
                                          (Prims.op_Star
                                           (FStar.Math.Lib.powx
                                            x_ae567c2fb75be05905677af440075565_0
                                            (Prims.op_Subtraction
                                             x_bb4e1c9af0265270f8e7a5f250f730e2_1
                                             (BoxInt 1)))
                                           (FStar.Math.Lib.powx
                                            x_ae567c2fb75be05905677af440075565_0
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_2)))))
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(126,32-126,35)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(126,32-126,35)
                                        (ApplyTT @x2 @x9)))
                                      :qid @query.16)))
                                   :qid @query.15)))
                                :qid @query.14))))
                            :qid @query.13)))
                         :qid @query.12))))
                     :qid @query.11))))
                 :qid @query.10)))))
            :qid @query.7)))
         :qid @query.6))))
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

; QUERY ID: (FStar.Math.Lib.powx_lemma2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b3a175d5fe7e210e025460fd58014e5c (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b3a175d5fe7e210e025460fd58014e5c))
  :named refinement_kinding_Tm_refine_b3a175d5fe7e210e025460fd58014e5c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
      ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
      (or
       ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
       (Valid
        ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
        (Prims.precedes U_zero U_zero Prims.int Prims.int @x2 @x3))
       ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
       (and
        ;; def=FStar.Math.Lib.fst(120,17-122,21); use=FStar.Math.Lib.fst(122,0-126,63)
        (Valid
         ;; def=FStar.Math.Lib.fst(120,17-122,21); use=FStar.Math.Lib.fst(122,0-126,63)
         (Prims.op_Equals_Equals_Equals U_zero Prims.int Prims.int @x2 @x3))
        ;; def=FStar.Math.Lib.fst(120,26-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
        (or
         ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
         (Valid
          ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
          (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x4 @x5))
         ;; def=FStar.Math.Lib.fst(120,26-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
         (and
          ;; def=FStar.Math.Lib.fst(120,26-122,23); use=FStar.Math.Lib.fst(122,0-126,63)
          (Valid
           ;; def=FStar.Math.Lib.fst(120,26-122,23); use=FStar.Math.Lib.fst(122,0-126,63)
           (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x4 @x5))
          ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
          (Valid
           ;; def=FStar.Math.Lib.fst(122,27-126,63); use=FStar.Math.Lib.fst(122,27-126,63)
           (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b3a175d5fe7e210e025460fd58014e5c))
  :named refinement_interpretation_Tm_refine_b3a175d5fe7e210e025460fd58014e5c))
; haseq for Tm_refine_b3a175d5fe7e210e025460fd58014e5c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(120,17-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b3a175d5fe7e210e025460fd58014e5c))
  :named haseqTm_refine_b3a175d5fe7e210e025460fd58014e5c))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Math.Lib.fst(120,44-121,40); use=FStar.Math.Lib.fst(122,8-122,19)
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
; Encoding query formula : forall (x: Prims.int)
;   (n: Prims.nat)
;   (m: Prims.nat)
;   (x: Prims.int)
;   (n: Prims.nat)
;   (m: Prims.nat{x << x \/ x === x /\ (n << n \/ n === n /\ m << m)})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n + m >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec powx_lemma2’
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
   ;; def=FStar.Math.Lib.fst(122,0-126,63); use=FStar.Math.Lib.fst(122,0-126,63)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.int)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.int)
       (HasType @x4 Prims.nat)
       (HasType @x5 (Tm_refine_b3a175d5fe7e210e025460fd58014e5c @x3 @x0 @x4 @x1 @x2))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(122,8-122,19)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(122,8-122,19)
       (>= (BoxInt_proj_0 (Prims.op_Addition @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Math.Lib.powx_lemma2, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Lib.abs (Term) Term)
(declare-fun Tm_refine_5b706f1316bc4c0722dc2171363a324f (Term) Term)
; Equation for FStar.Math.Lib.abs
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(65,4-65,7); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Math.Lib.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((FStar.Math.Lib.abs @x0))
    :qid equation_FStar.Math.Lib.abs))
  :named equation_FStar.Math.Lib.abs))
; haseq for Tm_refine_5b706f1316bc4c0722dc2171363a324f
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0))))
    :qid haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(64,30-64,48); use=FStar.Math.Lib.fst(65,4-65,7)
      (implies
       ;; def=FStar.Math.Lib.fst(64,31-64,37); use=FStar.Math.Lib.fst(65,4-65,7)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(65,4-65,7)
       (= @x1 @x2))
      ;; def=FStar.Math.Lib.fst(64,52-64,70); use=FStar.Math.Lib.fst(65,4-65,7)
      (implies
       ;; def=FStar.Math.Lib.fst(64,53-64,58); use=FStar.Math.Lib.fst(65,4-65,7)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(65,4-65,7)
       (= @x1 (Prims.op_Minus @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2)))
    :qid refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; free var typing
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(65,4-65,7); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.Math.Lib.abs @x0) (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
    :pattern ((FStar.Math.Lib.abs @x0))
    :qid typing_FStar.Math.Lib.abs))
  :named typing_FStar.Math.Lib.abs))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Math.Lib.abs (a * b) = FStar.Math.Lib.abs a * FStar.Math.Lib.abs b ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let abs_mul_lemma’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(130,24-130,26)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(129,43-129,72); use=FStar.Math.Lib.fst(130,24-130,26)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(129,43-129,72); use=FStar.Math.Lib.fst(130,24-130,26)
               (=
                (FStar.Math.Lib.abs (Prims.op_Star @x0 @x1))
                (Prims.op_Star (FStar.Math.Lib.abs @x0) (FStar.Math.Lib.abs @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(130,24-130,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(130,24-130,26)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(130,24-130,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(130,24-130,26)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Math.Lib.abs_mul_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (v: Prims.int) (p: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Math.Lib.abs (FStar.Math.Lib.signed_modulo v p) < p ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let signed_modulo_property’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(134,33-134,35)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(133,52-133,82); use=FStar.Math.Lib.fst(134,33-134,35)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(133,52-133,82); use=FStar.Math.Lib.fst(134,33-134,35)
               (<
                (BoxInt_proj_0 (FStar.Math.Lib.abs (FStar.Math.Lib.signed_modulo @x0 @x1)))
                (BoxInt_proj_0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(134,33-134,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(134,33-134,35)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(134,33-134,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(134,33-134,35)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Math.Lib.signed_modulo_property, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Math.Lib.abs (FStar.Math.Lib.div_non_eucl a b) <= FStar.Math.Lib.abs a ==>
;         p pure_result) ==>
;     ((a >= 0 ==> FStar.Math.Lib.abs a = a) /\ (a < 0 ==> FStar.Math.Lib.abs a = - a) ==>
;       FStar.Math.Lib.abs a >= 0) /\
;     (forall (return_val: Prims.nat).
;         return_val == FStar.Math.Lib.abs a ==>
;         (forall (pure_result: Prims.unit).
;             FStar.Math.Lib.abs a / b <= FStar.Math.Lib.abs a ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_non_eucl_decr_lemma’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(139,2-139,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(137,53-137,86); use=FStar.Math.Lib.fst(139,2-139,28)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(137,53-137,86); use=FStar.Math.Lib.fst(139,2-139,28)
               (<=
                (BoxInt_proj_0 (FStar.Math.Lib.abs (FStar.Math.Lib.div_non_eucl @x0 @x1)))
                (BoxInt_proj_0 (FStar.Math.Lib.abs @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,28)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Math.Lib.fst(139,2-139,28)
         (and
          (implies
           ;; def=FStar.Math.Lib.fst(64,30-64,70); use=FStar.Math.Lib.fst(139,19-139,26)
           (and
            ;; def=FStar.Math.Lib.fst(64,30-64,48); use=FStar.Math.Lib.fst(139,19-139,26)
            (implies
             ;; def=FStar.Math.Lib.fst(64,31-64,37); use=FStar.Math.Lib.fst(139,19-139,26)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(139,19-139,26)
             (= (FStar.Math.Lib.abs @x0) @x0))
            ;; def=FStar.Math.Lib.fst(64,52-64,70); use=FStar.Math.Lib.fst(139,19-139,26)
            (implies
             ;; def=FStar.Math.Lib.fst(64,53-64,58); use=FStar.Math.Lib.fst(139,19-139,26)
             (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(139,19-139,26)
             (= (FStar.Math.Lib.abs @x0) (Prims.op_Minus @x0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(139,19-139,26)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Math.Lib.fst(139,19-139,26)
            (>= (BoxInt_proj_0 (FStar.Math.Lib.abs @x0)) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Math.Lib.fst(139,2-139,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Math.Lib.fst(139,2-139,28)
              (= @x3 (FStar.Math.Lib.abs @x0)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(139,2-139,18)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.Math.Lib.fst(139,2-139,18)
                 (<=
                  (BoxInt_proj_0 (Prims.op_Division (FStar.Math.Lib.abs @x0) @x1))
                  (BoxInt_proj_0 (FStar.Math.Lib.abs @x0))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,18)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(139,2-139,18)
                 (ApplyTT @x2 @x4)))
               :qid @query.4)))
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

; QUERY ID: (FStar.Math.Lib.div_non_eucl_decr_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.int) (b: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     b > FStar.Math.Lib.abs a /\
;     (forall (pure_result: Prims.unit). FStar.Math.Lib.div_non_eucl a b = 0 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_non_eucl_bigger_denom_lemma’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Math.Lib.fst(143,12-143,23); use=FStar.Math.Lib.fst(145,42-145,44)
          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Math.Lib.abs @x0)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Math.Lib.fst(145,42-145,44)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Math.Lib.fst(144,12-144,34); use=FStar.Math.Lib.fst(145,42-145,44)
              (or
               label_2
               ;; def=FStar.Math.Lib.fst(144,12-144,34); use=FStar.Math.Lib.fst(145,42-145,44)
               (= (FStar.Math.Lib.div_non_eucl @x0 @x1) (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(145,42-145,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(145,42-145,44)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(145,42-145,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Math.Lib.fst(145,42-145,44)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Math.Lib.div_non_eucl_bigger_denom_lemma, 1)
; STATUS: unsat
