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
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; Encoding query formula : forall (_: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     _ /\ (forall (pure_result: Prims.unit). _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let assert_norm’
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
          ;; def=FStar.Pervasives.fst(48,16-48,17); use=FStar.Pervasives.fst(48,16-48,17)
          (Valid
           ;; def=FStar.Pervasives.fst(48,16-48,17); use=FStar.Pervasives.fst(48,16-48,17)
           @x0)
          ;; def=Prims.fst(409,36-409,97); use=FStar.Pervasives.fst(48,20-48,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Pervasives.fst(48,16-48,17); use=FStar.Pervasives.fst(48,16-48,17)
              (or
               label_2
               ;; def=FStar.Pervasives.fst(48,16-48,17); use=FStar.Pervasives.fst(48,16-48,17)
               (Valid
                ;; def=FStar.Pervasives.fst(48,16-48,17); use=FStar.Pervasives.fst(48,16-48,17)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(48,20-48,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(48,20-48,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(48,20-48,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(48,20-48,22)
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

; QUERY ID: (FStar.Pervasives.assert_norm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.norm_step () Term)
(declare-fun FStar.Pervasives.norm (Universe Term Term Term) Term)
; Constructor
(declare-fun Prims.Cons (Universe Term Term Term) Term)
; Projector
(declare-fun Prims.Cons_@0 (Term) Universe)
; Projector
(declare-fun Prims.Cons_@a (Term) Term)
; Projector
(declare-fun Prims.Cons_@hd (Term) Term)
; Projector
(declare-fun Prims.Cons_@tl (Term) Term)
; Constructor
(declare-fun Prims.Nil (Universe Term) Term)
; Projector
(declare-fun Prims.Nil_@0 (Term) Universe)
; Projector
(declare-fun Prims.Nil_@a (Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
; Discriminator definition
(define-fun is-Prims.Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 346)
  (=
   __@x0
   (Prims.Cons
    (Prims.Cons_@0 __@x0)
    (Prims.Cons_@a __@x0)
    (Prims.Cons_@hd __@x0)
    (Prims.Cons_@tl __@x0)))))
; Discriminator definition
(define-fun is-Prims.Nil ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 341) (= __@x0 (Prims.Nil (Prims.Nil_@0 __@x0) (Prims.Nil_@a __@x0)))))
; Assumption: Prims.list__uu___haseq
;;; Fact-ids: Name Prims.list__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Prims.list @u0 @x1)))
      :qid assumption_Prims.list__uu___haseq.1))
    :qid assumption_Prims.list__uu___haseq))
  :named assumption_Prims.list__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 346 (Term_constr_id (Prims.Cons @u0 @x1 @x2 @x3)))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Prims.Cons))
  :named constructor_distinct_Prims.Cons))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 341 (Term_constr_id (Prims.Nil @u0 @x1)))
    :pattern ((Prims.Nil @u0 @x1))
    :qid constructor_distinct_Prims.Nil))
  :named constructor_distinct_Prims.Nil))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x5)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x5))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid data_elim_Prims.Cons))
  :named data_elim_Prims.Cons))
; data constructor typing elim
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Nil @u1 @x2) (Prims.list @u1 @x3)))
    :qid data_elim_Prims.Nil))
  :named data_elim_Prims.Nil))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Prims.list @u1 @x2)))
     (HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Cons@tok))
  :named data_typing_intro_Prims.Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (Prims.Nil @u1 @x2) (Prims.list @u1 @x2)))
    :qid data_typing_intro_Prims.Nil@tok))
  :named data_typing_intro_Prims.Nil@tok))
; Equation for FStar.Pervasives.norm
;;; Fact-ids: Name FStar.Pervasives.norm; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fst(46,4-46,8); use=FStar.Pervasives.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Pervasives.norm @u0 @x1 @x2 @x3) @x3)
    :pattern ((FStar.Pervasives.norm @u0 @x1 @x2 @x3))
    :qid equation_FStar.Pervasives.norm))
  :named equation_FStar.Pervasives.norm))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3))
     (or
      (and (is-Prims.Nil @x1) (= @u2 (Prims.Nil_@0 @x1)) (= @x3 (Prims.Nil_@a @x1)))
      (and (is-Prims.Cons @x1) (= @u2 (Prims.Cons_@0 @x1)) (= @x3 (Prims.Cons_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Prims.list @u2 @x3)))
    :qid fuel_guarded_inversion_Prims.list))
  :named fuel_guarded_inversion_Prims.list))
; function token typing
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.norm_step (Tm_type U_zero))
  :named function_token_typing_FStar.NormSteps.norm_step))
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Prims.list@tok @u0)) :pattern ((Prims.list@tok @u0)) :qid kinding_Prims.list@tok))
   ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.list @u0 @x1) (Tm_type @u0)))
     :pattern ((Prims.list @u0 @x1))
     :qid kinding_Prims.list@tok.1)))
  :named kinding_Prims.list@tok))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@0 (Prims.Cons @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@0))
  :named projection_inverse_Prims.Cons_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@a (Prims.Cons @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@a))
  :named projection_inverse_Prims.Cons_@a))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@hd (Prims.Cons @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@hd))
  :named projection_inverse_Prims.Cons_@hd))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Prims.Cons_@tl (Prims.Cons @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid projection_inverse_Prims.Cons_@tl))
  :named projection_inverse_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@0 (Prims.Nil @u0 @x1)) @u0)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@0))
  :named projection_inverse_Prims.Nil_@0))
; Projection inverse
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.Nil_@a (Prims.Nil @u0 @x1)) @x1)
    :pattern ((Prims.Nil @u0 @x1))
    :qid projection_inverse_Prims.Nil_@a))
  :named projection_inverse_Prims.Nil_@a))
; subterm ordering
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5))
     (and
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (Prims.Cons @u1 @x2 @x3 @x4)))
      (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x4 (Prims.Cons @u1 @x2 @x3 @x4)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Prims.Cons @u1 @x2 @x3 @x4) (Prims.list @u1 @x5)))
    :qid subterm_ordering_Prims.Cons))
  :named subterm_ordering_Prims.Cons))
; name-token correspondence
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.norm_step (Tm_type U_zero)) :named typing_FStar.NormSteps.norm_step))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.norm; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fst(46,4-46,8); use=FStar.Pervasives.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Prims.list U_zero FStar.NormSteps.norm_step))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x2))
     (HasType (FStar.Pervasives.norm @u0 @x1 @x2 @x3) @x2))
    :pattern ((FStar.Pervasives.norm @u0 @x1 @x2 @x3))
    :qid typing_FStar.Pervasives.norm))
  :named typing_FStar.Pervasives.norm))
(push) ;; push{1
; universe local constant
(declare-fun uu___40 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.list FStar.NormSteps.norm_step) (_: Type) (_: _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Pervasives.norm _ _ == _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let norm_spec’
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
       (HasType @x0 (Prims.list U_zero FStar.NormSteps.norm_step))
       (HasType @x1 (Tm_type uu___40))
       (HasType @x2 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Pervasives.fst(54,23-54,25)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Pervasives.fst(54,23-54,25)
              (or
               label_2
               ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Pervasives.fst(54,23-54,25)
               (= (FStar.Pervasives.norm uu___40 @x0 @x1 @x2) @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(54,23-54,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(54,23-54,25)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(54,23-54,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(54,23-54,25)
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

; QUERY ID: (FStar.Pervasives.norm_spec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.pure_pre () Term)
(declare-fun Prims.pure_wp_ (Universe Term) Term)
(declare-fun Prims.pure_wp_monotonic (Universe Term Term) Term)
(declare-fun Prims.pure_wp_monotonic0 (Universe Term Term) Term)
(declare-fun Tm_abs_82f1c66fc52d7ca50506371b76a76b12 (Universe Term Term Term) Term)
(declare-fun Tm_abs_96b7f337b3562ccffc2244a2cee24380 (Term Universe Term Term) Term)
(declare-fun Tm_abs_992d2912e47ada08416febbacbd69f7e (Universe Term Term) Term)
; q: pure_post a -> Prims.GTot prop
(declare-fun Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 (Universe Term) Term)
; _: pure_post a -> pure_pre
(declare-fun Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u1 @x2))
     (and
      ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.pure_post @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u1 @x2)))
    :qid Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
  :named Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
; interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u1 @x2))
     (and
      ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.pure_post @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.pure_pre))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u1 @x2)))
    :qid Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
  :named Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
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
; Equation for Prims.pure_wp_monotonic0
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Prims.pure_wp_monotonic0 @u0 @x1 @x2)
     (Prims.l_Forall
      @u0
      (Prims.pure_post @u0 @x1)
      (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid defn_equation_Prims.pure_wp_monotonic0))
  :named defn_equation_Prims.pure_wp_monotonic0))
; Equation for Prims.pure_pre
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (= Prims.pure_pre Prims.prop) :named equation_Prims.pure_pre))
; Equation for Prims.pure_wp'
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,4-291,12); use=Prims.fst(291,4-291,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.pure_wp_ @u0 @x1) (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1))
    :pattern ((Prims.pure_wp_ @u0 @x1))
    :qid equation_Prims.pure_wp_))
  :named equation_Prims.pure_wp_))
; Equation for Prims.pure_wp_monotonic0
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Prims.pure_wp_monotonic0 @u0 @x1 @x2))
     ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Prims.pure_post @u0 @x1))
         (HasType @x4 (Prims.pure_post @u0 @x1))
         ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x1)
             ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
             (Valid
              ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
              (ApplyTT @x3 @x5)))
            ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
            (Valid
             ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
             (ApplyTT @x4 @x5)))
           :qid equation_Prims.pure_wp_monotonic0.2))
         ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
         (Valid
          ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
          (ApplyTT @x2 @x3)))
        ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
        (Valid
         ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
         (ApplyTT @x2 @x4)))
       :qid equation_Prims.pure_wp_monotonic0.1)))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid equation_Prims.pure_wp_monotonic0))
  :named equation_Prims.pure_wp_monotonic0))
; function token typing
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named function_token_typing_Prims.pure_pre))
; interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.l_Forall @u1 @x2 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x2 @u1 @x3 @x0))
      (Prims.l_imp (ApplyTT @x4 @x3) (ApplyTT @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
  :named interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
; interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
  :named interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
; interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_992d2912e47ada08416febbacbd69f7e @u1 @x2 @x3) @x0)
     (Prims.l_Forall
      @u1
      (Prims.pure_post @u1 @x2)
      (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_992d2912e47ada08416febbacbd69f7e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e))
  :named interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e))
; kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
  :named kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
; kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
  :named kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       @u0
       (Prims.pure_post @u0 @x1)
       (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)))
     ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Prims.pure_post @u0 @x1))
         (HasType @x4 (Prims.pure_post @u0 @x1))
         ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x1)
             ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
             (Valid
              ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
              (ApplyTT @x3 @x5)))
            ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
            (Valid
             ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
             (ApplyTT @x4 @x5)))
           :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6.2))
         ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
         (Valid
          ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
          (ApplyTT @x2 @x3)))
        ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
        (Valid
         ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
         (ApplyTT @x2 @x4)))
       :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        @u0
        (Prims.pure_post @u0 @x1)
        (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2))))
    :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6))
  :named l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u0 @x2 @x3)))
     ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
         (Valid
          ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
          (ApplyTT @x2 @x4)))
        ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
        (Valid
         ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
         (ApplyTT @x3 @x4)))
       :qid l_quant_interp_7619c62a8938877829d67e105734fb38.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_7619c62a8938877829d67e105734fb38))
  :named l_quant_interp_7619c62a8938877829d67e105734fb38))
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
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named typing_Prims.pure_pre))
; free var typing
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,4-291,12); use=Prims.fst(291,4-291,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.pure_wp_ @u0 @x1) (Tm_type @u0)))
    :pattern ((Prims.pure_wp_ @u0 @x1))
    :qid typing_Prims.pure_wp_))
  :named typing_Prims.pure_wp_))
; free var typing
;;; Fact-ids: Name Prims.pure_wp_monotonic; Namespace Prims
(assert
 (! ;; def=Prims.fst(303,4-303,21); use=Prims.fst(303,4-303,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp_ @u0 @x1)))
     (HasType (Prims.pure_wp_monotonic @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.pure_wp_monotonic @u0 @x1 @x2))
    :qid typing_Prims.pure_wp_monotonic))
  :named typing_Prims.pure_wp_monotonic))
; free var typing
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp_ @u0 @x1)))
     (HasType (Prims.pure_wp_monotonic0 @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid typing_Prims.pure_wp_monotonic0))
  :named typing_Prims.pure_wp_monotonic0))
; typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u0 @x1 @x2 @x3)
     (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1))
    :pattern ((Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
  :named typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
; typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
  :named typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
; typing_Tm_abs_992d2912e47ada08416febbacbd69f7e
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)
     (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1))
    :pattern ((Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2))
    :qid typing_Tm_abs_992d2912e47ada08416febbacbd69f7e))
  :named typing_Tm_abs_992d2912e47ada08416febbacbd69f7e))
(push) ;; push{1
; universe local constant
(declare-fun uu___71 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b028273c50bf0dccfaa15e1f465c8146 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(255,36-255,80); use=FStar.Pervasives.fsti(255,36-255,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b028273c50bf0dccfaa15e1f465c8146))
  :named refinement_kinding_Tm_refine_b028273c50bf0dccfaa15e1f465c8146))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(255,36-255,80); use=FStar.Pervasives.fsti(255,36-255,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.pure_wp_ @u2 @x3))
      ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(255,54-255,77)
      (Valid
       ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(255,54-255,77)
       (Prims.pure_wp_monotonic0 @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b028273c50bf0dccfaa15e1f465c8146))
  :named refinement_interpretation_Tm_refine_b028273c50bf0dccfaa15e1f465c8146))
; haseq for Tm_refine_b028273c50bf0dccfaa15e1f465c8146
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(255,36-255,80); use=FStar.Pervasives.fsti(255,36-255,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.pure_wp_ @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 @u0 @x1))))
    :qid haseqTm_refine_b028273c50bf0dccfaa15e1f465c8146))
  :named haseqTm_refine_b028273c50bf0dccfaa15e1f465c8146))
; Encoding query formula : forall (a: Type) (wp: Prims.pure_wp' a {Prims.pure_wp_monotonic0 a wp}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     Prims.pure_wp_monotonic0 a wp == Prims.pure_wp_monotonic a wp ==>
;     Prims.pure_wp_monotonic0 a wp ==> Prims.pure_wp_monotonic a wp
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pure_wp_intro’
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
       (HasType @x0 (Tm_type uu___71))
       (HasType @x1 (Tm_refine_b028273c50bf0dccfaa15e1f465c8146 uu___71 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Pervasives.fsti(257,2-257,15)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Pervasives.fsti(257,2-257,15)
          (= (Prims.pure_wp_monotonic0 uu___71 @x0 @x1) (Prims.pure_wp_monotonic uu___71 @x0 @x1))
          ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(258,2-258,4)
          (Valid
           ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(258,2-258,4)
           (Prims.pure_wp_monotonic0 uu___71 @x0 @x1)))
         ;; def=Prims.fst(305,38-305,60); use=FStar.Pervasives.fsti(258,2-258,4)
         (or
          label_1
          ;; def=Prims.fst(305,38-305,60); use=FStar.Pervasives.fsti(258,2-258,4)
          (Valid
           ;; def=Prims.fst(305,38-305,60); use=FStar.Pervasives.fsti(258,2-258,4)
           (Prims.pure_wp_monotonic uu___71 @x0 @x1))))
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

; QUERY ID: (FStar.Pervasives.pure_wp_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___54 () Universe)
(declare-fun label_1 () Bool)




(declare-fun Tm_abs_1cc78e7c4d14b5127736cae59e147dfb (Universe Term Term Term Term) Term)
; typing_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(263,46-263,72); use=FStar.Pervasives.fsti(263,46-263,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2))
    :pattern ((Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb))
  :named typing_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb))
; interpretation_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(263,46-263,72); use=FStar.Pervasives.fsti(263,46-263,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp (ApplyTT @x4 @x0) (ApplyTT @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb))
  :named interpretation_Tm_abs_1cc78e7c4d14b5127736cae59e147dfb))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(263,46-263,72); use=FStar.Pervasives.fsti(263,46-263,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       @u0
       (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2)
       (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Pervasives.fsti(263,46-263,72); use=FStar.Pervasives.fsti(263,46-263,72)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(263,57-263,63); use=FStar.Pervasives.fsti(263,57-263,63)
         (Valid
          ;; def=FStar.Pervasives.fsti(263,57-263,63); use=FStar.Pervasives.fsti(263,57-263,63)
          (ApplyTT @x3 @x5)))
        ;; def=FStar.Pervasives.fsti(263,68-263,71); use=FStar.Pervasives.fsti(263,68-263,71)
        (Valid
         ;; def=FStar.Pervasives.fsti(263,68-263,71); use=FStar.Pervasives.fsti(263,68-263,71)
         (ApplyTT @x4 @x5)))
       :qid l_quant_interp_8e4d566857f677d0e814adbf97b24516.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        @u0
        (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2)
        (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_8e4d566857f677d0e814adbf97b24516))
  :named l_quant_interp_8e4d566857f677d0e814adbf97b24516))

(declare-fun Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e (Universe Term Term Term) Term)
; typing_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(263,39-263,72); use=FStar.Pervasives.fsti(263,39-263,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e @u0 @x1 @x2 @x3)
     (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1))
    :pattern ((Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e))
  :named typing_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e))
; interpretation_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(263,39-263,72); use=FStar.Pervasives.fsti(263,39-263,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e @u1 @x2 @x3 @x4) @x0)
     (Prims.l_and
      @x3
      (Prims.l_Forall
       @u1
       (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u1 @x3 @x2)
       (Tm_abs_1cc78e7c4d14b5127736cae59e147dfb @u1 @x3 @x2 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e))
  :named interpretation_Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e))
; Encoding query formula : forall (a: Type) (pre: Prims.pure_pre) (post: Prims.pure_post' a pre).
;   (* - Could not prove post-condition *)
;   Prims.pure_wp_monotonic0 a (fun p -> pre /\ (forall (a: _: a{pre}). post a ==> p a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div_hoare_to_wp’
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
       (HasType @x0 (Tm_type uu___54))
       (HasType @x1 Prims.pure_pre)
       (HasType @x2 (Prims.pure_post_ uu___54 @x0 @x1)))
      ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(263,39-263,72)
      (or
       label_1
       ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(263,39-263,72)
       (Valid
        ;; def=FStar.Pervasives.fsti(255,54-255,77); use=FStar.Pervasives.fsti(263,39-263,72)
        (Prims.pure_wp_monotonic0
         uu___54
         @x0
         (Tm_abs_a90bd918ad9a61c093e61fbec7a39f7e uu___54 @x0 @x1 @x2)))))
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

; QUERY ID: (FStar.Pervasives.div_hoare_to_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.E (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.E_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.E_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.E_@e (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Err (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Err_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Err_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Err_@msg (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.V (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.V_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.V_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.V_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.result (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.result@tok (Universe) Term)
(declare-fun FStar.Pervasives.uu___is_V (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.exn () Term)
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b (Universe Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.E ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 295)
  (=
   __@x0
   (FStar.Pervasives.E
    (FStar.Pervasives.E_@0 __@x0)
    (FStar.Pervasives.E_@a __@x0)
    (FStar.Pervasives.E_@e __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Err ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 300)
  (=
   __@x0
   (FStar.Pervasives.Err
    (FStar.Pervasives.Err_@0 __@x0)
    (FStar.Pervasives.Err_@a __@x0)
    (FStar.Pervasives.Err_@msg __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.V ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 290)
  (=
   __@x0
   (FStar.Pervasives.V
    (FStar.Pervasives.V_@0 __@x0)
    (FStar.Pervasives.V_@a __@x0)
    (FStar.Pervasives.V_@v __@x0)))))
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
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 295 (Term_constr_id (FStar.Pervasives.E @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.E @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.E))
  :named constructor_distinct_FStar.Pervasives.E))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 300 (Term_constr_id (FStar.Pervasives.Err @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Err @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Err))
  :named constructor_distinct_FStar.Pervasives.Err))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 290 (Term_constr_id (FStar.Pervasives.V @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.V @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.V))
  :named constructor_distinct_FStar.Pervasives.V))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 283 (Term_constr_id (FStar.Pervasives.result @u0 @x1)))
    :pattern ((FStar.Pervasives.result @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.result))
  :named constructor_distinct_FStar.Pervasives.result))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (= 329 (Term_constr_id Prims.exn)) :named constructor_distinct_Prims.exn))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 Prims.exn)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid data_elim_FStar.Pervasives.E))
  :named data_elim_FStar.Pervasives.E))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 Prims.string)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Err))
  :named data_elim_FStar.Pervasives.Err))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid data_elim_FStar.Pervasives.V))
  :named data_elim_FStar.Pervasives.V))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 Prims.exn))
     (HasTypeFuel @u0 (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.E@tok))
  :named data_typing_intro_FStar.Pervasives.E@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 Prims.string))
     (HasTypeFuel @u0 (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Err@tok))
  :named data_typing_intro_FStar.Pervasives.Err@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel @u0 (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.V@tok))
  :named data_typing_intro_FStar.Pervasives.V@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_V; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.uu___is_V @u0 @x1 @x2) (BoxBool (is-FStar.Pervasives.V @x2)))
    :pattern ((FStar.Pervasives.uu___is_V @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.V))
  :named disc_equation_FStar.Pervasives.V))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe))
   (! (= 284 (Term_constr_id (FStar.Pervasives.result@tok @u0)))
    :pattern ((FStar.Pervasives.result@tok @u0))
    :qid fresh_token_FStar.Pervasives.result@tok))
  :named fresh_token_FStar.Pervasives.result@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.result @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.V @x1)
       (= @u2 (FStar.Pervasives.V_@0 @x1))
       (= @x3 (FStar.Pervasives.V_@a @x1)))
      (and
       (is-FStar.Pervasives.E @x1)
       (= @u2 (FStar.Pervasives.E_@0 @x1))
       (= @x3 (FStar.Pervasives.E_@a @x1)))
      (and
       (is-FStar.Pervasives.Err @x1)
       (= @u2 (FStar.Pervasives.Err_@0 @x1))
       (= @x3 (FStar.Pervasives.Err_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.result @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.result))
  :named fuel_guarded_inversion_FStar.Pervasives.result))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named function_token_typing_Prims.exn))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b
;;; Fact-ids: Name FStar.Pervasives.__proj__V__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.result @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u0 @x1))))
    :qid haseqTm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
  :named haseqTm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.result@tok @u0))
     :pattern ((FStar.Pervasives.result@tok @u0))
     :qid kinding_FStar.Pervasives.result@tok))
   ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.result @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.result @u0 @x1))
     :qid kinding_FStar.Pervasives.result@tok.1)))
  :named kinding_FStar.Pervasives.result@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.E_@0 (FStar.Pervasives.E @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.E_@0))
  :named projection_inverse_FStar.Pervasives.E_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.E_@a (FStar.Pervasives.E @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.E_@a))
  :named projection_inverse_FStar.Pervasives.E_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.E_@e (FStar.Pervasives.E @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.E @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.E_@e))
  :named projection_inverse_FStar.Pervasives.E_@e))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Err_@0 (FStar.Pervasives.Err @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Err @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Err_@0))
  :named projection_inverse_FStar.Pervasives.Err_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Err_@a (FStar.Pervasives.Err @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Err @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Err_@a))
  :named projection_inverse_FStar.Pervasives.Err_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Err_@msg (FStar.Pervasives.Err @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Err @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Err_@msg))
  :named projection_inverse_FStar.Pervasives.Err_@msg))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.V_@0 (FStar.Pervasives.V @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.V @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.V_@0))
  :named projection_inverse_FStar.Pervasives.V_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.V_@a (FStar.Pervasives.V @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.V @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.V_@a))
  :named projection_inverse_FStar.Pervasives.V_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.V_@v (FStar.Pervasives.V @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.V @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.V_@v))
  :named projection_inverse_FStar.Pervasives.V_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.__proj__V__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.result @u2 @x3))
      ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
      (BoxBool_proj_0 (FStar.Pervasives.uu___is_V @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
  :named refinement_interpretation_Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.__proj__V__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
  :named refinement_kinding_Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Pervasives.E @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.E @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.E))
  :named subterm_ordering_FStar.Pervasives.E))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Pervasives.Err @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.Err @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Err))
  :named subterm_ordering_FStar.Pervasives.Err))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4))
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Pervasives.V @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Pervasives.V @u1 @x2 @x3) (FStar.Pervasives.result @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.V))
  :named subterm_ordering_FStar.Pervasives.V))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Pervasives.result@tok @u0) @x1) (FStar.Pervasives.result @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.result@tok @u0) @x1))
    :pattern ((FStar.Pervasives.result @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.result@tok))
  :named token_correspondence_FStar.Pervasives.result@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_V; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.result @u0 @x1)))
     (HasType (FStar.Pervasives.uu___is_V @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_V @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.uu___is_V))
  :named typing_FStar.Pervasives.uu___is_V))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named typing_Prims.exn))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
(push) ;; push{1
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Pervasives.result a {V? _}).
;   (* - Could not prove post-condition *) ~(V? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__V__item__v’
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
       (HasType @x0 (Tm_type uu___37))
       (HasType @x1 (Tm_refine_d2e087ea792a0b5b7ed525f7da9e918b uu___37 @x0))
       ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,8-374,9)
       (not
        ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,8-374,9)
        (BoxBool_proj_0 (FStar.Pervasives.uu___is_V uu___37 @x0 @x1))))
      label_1)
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

; QUERY ID: (FStar.Pervasives.__proj__V__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.uu___is_E (Universe Term Term) Term)
(declare-fun Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f (Universe Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_E; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.uu___is_E @u0 @x1 @x2) (BoxBool (is-FStar.Pervasives.E @x2)))
    :pattern ((FStar.Pervasives.uu___is_E @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.E))
  :named disc_equation_FStar.Pervasives.E))
; haseq for Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f
;;; Fact-ids: Name FStar.Pervasives.__proj__E__item__e; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.result @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u0 @x1))))
    :qid haseqTm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
  :named haseqTm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.__proj__E__item__e; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.result @u2 @x3))
      ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
      (BoxBool_proj_0 (FStar.Pervasives.uu___is_E @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
  :named refinement_interpretation_Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.__proj__E__item__e; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
  :named refinement_kinding_Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_E; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.result @u0 @x1)))
     (HasType (FStar.Pervasives.uu___is_E @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_E @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.uu___is_E))
  :named typing_FStar.Pervasives.uu___is_E))
(push) ;; push{1
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Pervasives.result a {E? _}).
;   (* - Could not prove post-condition *) ~(E? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__E__item__e’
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
       (HasType @x0 (Tm_type uu___37))
       (HasType @x1 (Tm_refine_ec8b3afdbbbae99f3079b3eff51c0e9f uu___37 @x0))
       ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,8-375,9)
       (not
        ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,8-375,9)
        (BoxBool_proj_0 (FStar.Pervasives.uu___is_E uu___37 @x0 @x1))))
      label_1)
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

; QUERY ID: (FStar.Pervasives.__proj__E__item__e, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.uu___is_Err (Universe Term Term) Term)
(declare-fun Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 (Universe Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.uu___is_Err @u0 @x1 @x2) (BoxBool (is-FStar.Pervasives.Err @x2)))
    :pattern ((FStar.Pervasives.uu___is_Err @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Err))
  :named disc_equation_FStar.Pervasives.Err))
; haseq for Tm_refine_9cc86ad5cb4cddea40ab277934eb0979
;;; Fact-ids: Name FStar.Pervasives.__proj__Err__item__msg; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.result @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u0 @x1))))
    :qid haseqTm_refine_9cc86ad5cb4cddea40ab277934eb0979))
  :named haseqTm_refine_9cc86ad5cb4cddea40ab277934eb0979))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.__proj__Err__item__msg; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.result @u2 @x3))
      ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
      (BoxBool_proj_0 (FStar.Pervasives.uu___is_Err @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_9cc86ad5cb4cddea40ab277934eb0979))
  :named refinement_interpretation_Tm_refine_9cc86ad5cb4cddea40ab277934eb0979))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.__proj__Err__item__msg; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_9cc86ad5cb4cddea40ab277934eb0979))
  :named refinement_kinding_Tm_refine_9cc86ad5cb4cddea40ab277934eb0979))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.result @u0 @x1)))
     (HasType (FStar.Pervasives.uu___is_Err @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Err @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.uu___is_Err))
  :named typing_FStar.Pervasives.uu___is_Err))
(push) ;; push{1
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: FStar.Pervasives.result a {Err? _}).
;   (* - Could not prove post-condition *) ~(Err? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Err__item__msg’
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
       (HasType @x0 (Tm_type uu___37))
       (HasType @x1 (Tm_refine_9cc86ad5cb4cddea40ab277934eb0979 uu___37 @x0))
       ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,10-376,13)
       (not
        ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,10-376,13)
        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Err uu___37 @x0 @x1))))
      label_1)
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

; QUERY ID: (FStar.Pervasives.__proj__Err__item__msg, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.ex_post (Universe Term) Term)
(declare-fun FStar.Pervasives.ex_post_ (Universe Term Term) Term)
(declare-fun FStar.Pervasives.ex_pre () Term)
(declare-fun FStar.Pervasives.ex_wp (Universe Term) Term)
(declare-fun Prims.guard_free (Term) Term)
; _: result a {pre} -> prop
(declare-fun Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba (Universe Term Term) Term)
; _: ex_post a -> ex_pre
(declare-fun Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 (Universe Term) Term)
(declare-fun Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda (Universe Term Term) Term)
; interpretation_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,62); use=FStar.Pervasives.fsti(382,37-382,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u1 @x2 @x3))
     (and
      ;; def=FStar.Pervasives.fsti(382,37-382,62); use=FStar.Pervasives.fsti(382,37-382,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Pervasives_interpretation_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u1 @x2 @x3)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
  :named FStar.Pervasives_interpretation_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
; interpretation_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4
;;; Fact-ids: Name FStar.Pervasives.ex_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(388,22-388,41); use=FStar.Pervasives.fsti(388,22-388,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 @u1 @x2))
     (and
      ;; def=FStar.Pervasives.fsti(388,22-388,41); use=FStar.Pervasives.fsti(388,22-388,41)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Pervasives.ex_post @u1 @x2))
         (HasType (ApplyTT @x0 @x3) FStar.Pervasives.ex_pre))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives_interpretation_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 @u1 @x2)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4))
  :named FStar.Pervasives_interpretation_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4))
; Equation for FStar.Pervasives.ex_post
;;; Fact-ids: Name FStar.Pervasives.ex_post; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(385,4-385,11); use=FStar.Pervasives.fsti(385,4-385,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.ex_post @u0 @x1) (FStar.Pervasives.ex_post_ @u0 @x1 Prims.l_True))
    :pattern ((FStar.Pervasives.ex_post @u0 @x1))
    :qid equation_FStar.Pervasives.ex_post))
  :named equation_FStar.Pervasives.ex_post))
; Equation for FStar.Pervasives.ex_post'
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,4-382,12); use=FStar.Pervasives.fsti(382,4-382,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.ex_post_ @u0 @x1 @x2)
     (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x2 @x1))
    :pattern ((FStar.Pervasives.ex_post_ @u0 @x1 @x2))
    :qid equation_FStar.Pervasives.ex_post_))
  :named equation_FStar.Pervasives.ex_post_))
; Equation for FStar.Pervasives.ex_pre
;;; Fact-ids: Name FStar.Pervasives.ex_pre; Namespace FStar.Pervasives
(assert
 (! (= FStar.Pervasives.ex_pre Prims.prop) :named equation_FStar.Pervasives.ex_pre))
; Equation for FStar.Pervasives.ex_wp
;;; Fact-ids: Name FStar.Pervasives.ex_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(388,4-388,9); use=FStar.Pervasives.fsti(388,4-388,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.ex_wp @u0 @x1) (Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 @u0 @x1))
    :pattern ((FStar.Pervasives.ex_wp @u0 @x1))
    :qid equation_FStar.Pervasives.ex_wp))
  :named equation_FStar.Pervasives.ex_wp))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.ex_pre; Namespace FStar.Pervasives
(assert
 (! (HasType FStar.Pervasives.ex_pre (Tm_type U_zero))
  :named function_token_typing_FStar.Pervasives.ex_pre))
; haseq for Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,54); use=FStar.Pervasives.fsti(382,37-382,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.result @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2))))
    :qid haseqTm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
  :named haseqTm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
; kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,62); use=FStar.Pervasives.fsti(382,37-382,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
  :named kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
; kinding_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4
;;; Fact-ids: Name FStar.Pervasives.ex_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(388,22-388,41); use=FStar.Pervasives.fsti(388,22-388,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4))
  :named kinding_Tm_arrow_f899264a6b9b9c772d6228f0952fb7f4))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,54); use=FStar.Pervasives.fsti(382,37-382,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.result @u2 @x4))
      ;; def=FStar.Pervasives.fsti(382,24-382,27); use=FStar.Pervasives.fsti(382,50-382,53)
      (Valid
       ;; def=FStar.Pervasives.fsti(382,24-382,27); use=FStar.Pervasives.fsti(382,50-382,53)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
  :named refinement_interpretation_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,54); use=FStar.Pervasives.fsti(382,37-382,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
  :named refinement_kinding_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ex_post; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(385,4-385,11); use=FStar.Pervasives.fsti(385,4-385,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Pervasives.ex_post @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Pervasives.ex_post @u0 @x1))
    :qid typing_FStar.Pervasives.ex_post))
  :named typing_FStar.Pervasives.ex_post))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,4-382,12); use=FStar.Pervasives.fsti(382,4-382,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.prop))
     (HasType (FStar.Pervasives.ex_post_ @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.Pervasives.ex_post_ @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.ex_post_))
  :named typing_FStar.Pervasives.ex_post_))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ex_pre; Namespace FStar.Pervasives
(assert
 (! (HasType FStar.Pervasives.ex_pre (Tm_type U_zero)) :named typing_FStar.Pervasives.ex_pre))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ex_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(388,4-388,9); use=FStar.Pervasives.fsti(388,4-388,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Pervasives.ex_wp @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Pervasives.ex_wp @u0 @x1))
    :qid typing_FStar.Pervasives.ex_wp))
  :named typing_FStar.Pervasives.ex_wp))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
; universe local constant
(declare-fun uu___154 () Universe)
; universe local constant
(declare-fun uu___155 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> ex_wp b
(declare-fun Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(397,16-397,63); use=FStar.Pervasives.fsti(397,49-397,63)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
  :named kinding_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(397,16-397,63); use=FStar.Pervasives.fsti(397,49-397,63)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x2 @u3 @x4 @u5)))
    :qid FStar.Pervasives_pre_typing_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
  :named FStar.Pervasives_pre_typing_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
; interpretation_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(397,16-397,63); use=FStar.Pervasives.fsti(397,49-397,63)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Pervasives.fsti(397,16-397,63); use=FStar.Pervasives.fsti(397,49-397,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.ex_wp @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives_interpretation_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x1 @u2 @x3 @u4)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
  :named FStar.Pervasives_interpretation_Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp1: FStar.Pervasives.ex_wp a)
;   (wp2: (_: a -> FStar.Pervasives.ex_wp b))
;   (p: FStar.Pervasives.ex_post b).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post b).
;     (forall (rb: FStar.Pervasives.result b). {:pattern Prims.guard_free (k rb)} p rb ==> k rb) ==>
;     (forall (_: FStar.Pervasives.result a).
;         (* - Could not prove post-condition *)
;         forall (k: Prims.pure_post Prims.prop).
;           (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;           ~(V? _) /\ ~(E? _) /\ ~(Err? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ex_bind_wp’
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
       (HasType @x0 (Tm_type uu___154))
       (HasType @x1 (Tm_type uu___155))
       (HasType @x2 (FStar.Pervasives.ex_wp uu___154 @x0))
       (HasType @x3 (Tm_arrow_3eeae24ab743f9137693cf33bdf32ba6 @x0 uu___155 @x1 uu___154))
       (HasType @x4 (FStar.Pervasives.ex_post uu___155 @x1)))
      ;; def=FStar.Pervasives.fsti(399,2-404,32); use=FStar.Pervasives.fsti(399,2-404,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.ex_post uu___155 @x1))
          ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.Pervasives.fsti(400,4-400,73)
          (forall ((@x6 Term))
           (! ;; def=FStar.Pervasives.fsti(400,59-400,72); use=FStar.Pervasives.fsti(400,59-400,72)
            (implies
             ;; def=FStar.Pervasives.fsti(400,59-400,63); use=FStar.Pervasives.fsti(400,59-400,63)
             (or
              label_1
              ;; def=FStar.Pervasives.fsti(400,59-400,63); use=FStar.Pervasives.fsti(400,59-400,63)
              (Valid
               ;; def=FStar.Pervasives.fsti(400,59-400,63); use=FStar.Pervasives.fsti(400,59-400,63)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Pervasives.fsti(400,68-400,72)
             (Valid
              ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.Pervasives.fsti(400,68-400,72)
              (ApplyTT @x5 @x6)))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         ;; def=FStar.Pervasives.fsti(400,4-404,32); use=FStar.Pervasives.fsti(400,4-404,32)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 (FStar.Pervasives.result uu___154 @x0))
            ;; def=FStar.Pervasives.fsti(400,4-404,32); use=FStar.Pervasives.fsti(400,4-404,32)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 (Prims.pure_post U_zero Prims.prop))
                ;; def=Prims.fst(368,29-368,90); use=FStar.Pervasives.fsti(401,9-404,31)
                (forall ((@x8 Term))
                 (! ;; def=Prims.fst(368,86-368,89); use=FStar.Pervasives.fsti(401,9-404,31)
                  (Valid
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Pervasives.fsti(401,9-404,31)
                   (ApplyTT @x7 @x8))
                  :pattern ((ApplyTT @x7 @x8))
                  :qid @query.5))
                ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                (not
                 ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                 (BoxBool_proj_0 (FStar.Pervasives.uu___is_V uu___154 @x0 @x6)))
                ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                (not
                 ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                 (BoxBool_proj_0 (FStar.Pervasives.uu___is_E uu___154 @x0 @x6)))
                ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                (not
                 ;; def=FStar.Pervasives.fsti(401,10-404,30); use=FStar.Pervasives.fsti(401,10-404,30)
                 (BoxBool_proj_0 (FStar.Pervasives.uu___is_Err uu___154 @x0 @x6))))
               label_2)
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

; QUERY ID: (FStar.Pervasives.ex_bind_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___51 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pre: FStar.Pervasives.ex_pre)
;   (post: FStar.Pervasives.ex_post' a pre)
;   (p: FStar.Pervasives.ex_post a).
;   (* - Could not prove post-condition *)
;   pre ==>
;   (forall (r: FStar.Pervasives.result a).
;       (* - Subtyping check failed\n  - Expected type _: result a {pre} got type result a *) pre)
; Context: While encoding a query
; While typechecking the top-level declaration ‘effect FStar.Pervasives.Exn a pre post = FStar.Pervasives.EXN a’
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
       (HasType @x0 (Tm_type uu___51))
       (HasType @x1 FStar.Pervasives.ex_pre)
       (HasType @x2 (FStar.Pervasives.ex_post_ uu___51 @x0 @x1))
       (HasType @x3 (FStar.Pervasives.ex_post uu___51 @x0))
       ;; def=FStar.Pervasives.fsti(444,22-444,25); use=FStar.Pervasives.fsti(445,31-445,34)
       (Valid
        ;; def=FStar.Pervasives.fsti(444,22-444,25); use=FStar.Pervasives.fsti(445,31-445,34)
        @x1))
      ;; def=FStar.Pervasives.fsti(445,31-445,76); use=FStar.Pervasives.fsti(444,7-444,10)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Pervasives.result uu___51 @x0))
         ;; def=FStar.Pervasives.fsti(444,22-444,25); use=FStar.Pervasives.fsti(445,66-445,67)
         (or
          label_1
          ;; def=FStar.Pervasives.fsti(444,22-444,25); use=FStar.Pervasives.fsti(444,53-444,56)
          (Valid
           ;; def=FStar.Pervasives.fsti(444,22-444,25); use=FStar.Pervasives.fsti(444,53-444,56)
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

; QUERY ID: (FStar.Pervasives.Exn, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.all_post_h (Universe Universe Term Term) Term)
(declare-fun FStar.Pervasives.all_post_h_ (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.all_pre_h (Universe Term) Term)
(declare-fun FStar.Pervasives.all_wp_h (Universe Universe Term Term) Term)
; _: result a -> _: h{pre} -> prop
(declare-fun Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe (Universe Term Universe Term Term) Term)
; _: all_post_h h a -> all_pre_h h
(declare-fun Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac (Universe Universe Term Term) Term)
; interpretation_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe
;;; Fact-ids: Name FStar.Pervasives.all_post_h'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(477,42-477,71); use=FStar.Pervasives.fsti(477,42-477,71)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe @u1 @x2 @u3 @x4 @x5))
     (and
      ;; def=FStar.Pervasives.fsti(477,42-477,71); use=FStar.Pervasives.fsti(477,42-477,71)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Pervasives.result @u1 @x2))
          (HasType @x7 (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u3 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Pervasives_interpretation_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fsti(477,42-477,71); use=FStar.Pervasives.fsti(477,42-477,71)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 (FStar.Pervasives.result @u1 @x2)) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Pervasives_interpretation_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe @u1 @x2 @u3 @x4 @x5)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe))
  :named FStar.Pervasives_interpretation_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe))
; interpretation_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac
;;; Fact-ids: Name FStar.Pervasives.all_wp_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(483,27-483,56); use=FStar.Pervasives.fsti(483,27-483,56)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Pervasives.fsti(483,27-483,56); use=FStar.Pervasives.fsti(483,27-483,56)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.all_post_h @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) (FStar.Pervasives.all_pre_h @u1 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Pervasives_interpretation_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac @u1 @u2 @x3 @x4)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac))
  :named FStar.Pervasives_interpretation_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac))
; Equation for FStar.Pervasives.all_post_h
;;; Fact-ids: Name FStar.Pervasives.all_post_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(480,4-480,14); use=FStar.Pervasives.fsti(480,4-480,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Pervasives.all_post_h @u0 @u1 @x2 @x3)
     (FStar.Pervasives.all_post_h_ @u0 @u1 @x2 @x3 Prims.l_True))
    :pattern ((FStar.Pervasives.all_post_h @u0 @u1 @x2 @x3))
    :qid equation_FStar.Pervasives.all_post_h))
  :named equation_FStar.Pervasives.all_post_h))
; Equation for FStar.Pervasives.all_post_h'
;;; Fact-ids: Name FStar.Pervasives.all_post_h'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(477,4-477,15); use=FStar.Pervasives.fsti(477,4-477,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.all_post_h_ @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe @u1 @x3 @u0 @x4 @x2))
    :pattern ((FStar.Pervasives.all_post_h_ @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.all_post_h_))
  :named equation_FStar.Pervasives.all_post_h_))
; Equation for FStar.Pervasives.all_pre_h
;;; Fact-ids: Name FStar.Pervasives.all_pre_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(474,4-474,13); use=FStar.Pervasives.fsti(474,4-474,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.all_pre_h @u0 @x1) (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((FStar.Pervasives.all_pre_h @u0 @x1))
    :qid equation_FStar.Pervasives.all_pre_h))
  :named equation_FStar.Pervasives.all_pre_h))
; Equation for FStar.Pervasives.all_wp_h
;;; Fact-ids: Name FStar.Pervasives.all_wp_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(483,4-483,12); use=FStar.Pervasives.fsti(483,4-483,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Pervasives.all_wp_h @u0 @u1 @x2 @x3)
     (Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac @u0 @u1 @x2 @x3))
    :pattern ((FStar.Pervasives.all_wp_h @u0 @u1 @x2 @x3))
    :qid equation_FStar.Pervasives.all_wp_h))
  :named equation_FStar.Pervasives.all_wp_h))
; kinding_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe
;;; Fact-ids: Name FStar.Pervasives.all_post_h'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(477,42-477,71); use=FStar.Pervasives.fsti(477,42-477,71)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe @u0 @x1 @u2 @x3 @x4)
     (Tm_type (U_max @u0 @u2)))
    :pattern
     ((HasType
       (Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe @u0 @x1 @u2 @x3 @x4)
       (Tm_type (U_max @u0 @u2))))
    :qid kinding_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe))
  :named kinding_Tm_arrow_8d6de6fb05ea944a7f00f474ce1d6bbe))
; kinding_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac
;;; Fact-ids: Name FStar.Pervasives.all_wp_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(483,27-483,56); use=FStar.Pervasives.fsti(483,27-483,56)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac))
  :named kinding_Tm_arrow_9378cda6c83ce29b8dfd135b80a30bac))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.all_post_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(480,4-480,14); use=FStar.Pervasives.fsti(480,4-480,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Pervasives.all_post_h @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Pervasives.all_post_h @u0 @u1 @x2 @x3))
    :qid typing_FStar.Pervasives.all_post_h))
  :named typing_FStar.Pervasives.all_post_h))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.all_post_h'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(477,4-477,15); use=FStar.Pervasives.fsti(477,4-477,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)) (HasType @x4 Prims.prop))
     (HasType (FStar.Pervasives.all_post_h_ @u0 @u1 @x2 @x3 @x4) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Pervasives.all_post_h_ @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.all_post_h_))
  :named typing_FStar.Pervasives.all_post_h_))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.all_pre_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(474,4-474,13); use=FStar.Pervasives.fsti(474,4-474,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Pervasives.all_pre_h @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Pervasives.all_pre_h @u0 @x1))
    :qid typing_FStar.Pervasives.all_pre_h))
  :named typing_FStar.Pervasives.all_pre_h))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.all_wp_h; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(483,4-483,12); use=FStar.Pervasives.fsti(483,4-483,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Pervasives.all_wp_h @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Pervasives.all_wp_h @u0 @u1 @x2 @x3))
    :qid typing_FStar.Pervasives.all_wp_h))
  :named typing_FStar.Pervasives.all_wp_h))
(push) ;; push{1
; universe local constant
(declare-fun uu___134 () Universe)
; universe local constant
(declare-fun uu___135 () Universe)
; universe local constant
(declare-fun uu___136 () Universe)
(declare-fun label_1 () Bool)
; _: a -> all_wp_h heap b
(declare-fun
 Tm_arrow_c49da414685cf3aa99cd870495e4539b
 (Term Universe Universe Term Term Universe)
 Term)
; kinding_Tm_arrow_c49da414685cf3aa99cd870495e4539b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(495,7-497,35); use=FStar.Pervasives.fsti(497,13-497,35)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (HasType
     (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x0 @u1 @u2 @x3 @x4 @u5)
     (Tm_type (U_max (U_max @u1 @u2) @u5)))
    :pattern
     ((HasType
       (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x0 @u1 @u2 @x3 @x4 @u5)
       (Tm_type (U_max (U_max @u1 @u2) @u5))))
    :qid kinding_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
  :named kinding_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(495,7-497,35); use=FStar.Pervasives.fsti(497,13-497,35)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x2 @u3 @u4 @x5 @x6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x2 @u3 @u4 @x5 @x6 @u7)))
    :qid FStar.Pervasives_pre_typing_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
  :named FStar.Pervasives_pre_typing_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
; interpretation_Tm_arrow_c49da414685cf3aa99cd870495e4539b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(495,7-497,35); use=FStar.Pervasives.fsti(497,13-497,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x1 @u2 @u3 @x4 @x5 @u6))
     (and
      ;; def=FStar.Pervasives.fsti(495,7-497,35); use=FStar.Pervasives.fsti(497,13-497,35)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x1)
         (HasType (ApplyTT @x0 @x7) (FStar.Pervasives.all_wp_h @u2 @u3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Pervasives_interpretation_Tm_arrow_c49da414685cf3aa99cd870495e4539b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x1 @u2 @u3 @x4 @x5 @u6)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
  :named FStar.Pervasives_interpretation_Tm_arrow_c49da414685cf3aa99cd870495e4539b))
; Encoding query formula : forall (heap: Type)
;   (a: Type)
;   (b: Type)
;   (wp1: FStar.Pervasives.all_wp_h heap a)
;   (wp2: (_: a -> FStar.Pervasives.all_wp_h heap b))
;   (p: FStar.Pervasives.all_post_h heap b)
;   (h0: heap).
;   (* - Could not prove post-condition *)
;   forall (ra: FStar.Pervasives.result a) (h1: heap).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post Prims.prop).
;       (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;       ~(V? ra) /\ ~(E? ra) /\ ~(Err? ra) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let all_bind_wp’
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
       (HasType @x0 (Tm_type uu___134))
       (HasType @x1 (Tm_type uu___135))
       (HasType @x2 (Tm_type uu___136))
       (HasType @x3 (FStar.Pervasives.all_wp_h uu___134 uu___135 @x0 @x1))
       (HasType
        @x4
        (Tm_arrow_c49da414685cf3aa99cd870495e4539b @x1 uu___134 uu___136 @x0 @x2 uu___135))
       (HasType @x5 (FStar.Pervasives.all_post_h uu___134 uu___136 @x0 @x2))
       (HasType @x6 @x0))
      ;; def=FStar.Pervasives.fsti(501,2-506,6); use=FStar.Pervasives.fsti(501,2-506,6)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 (FStar.Pervasives.result uu___135 @x1)) (HasType @x8 @x0))
         ;; def=FStar.Pervasives.fsti(501,2-506,6); use=FStar.Pervasives.fsti(501,2-506,6)
         (forall ((@x9 Term))
          (! (implies
            (and
             (HasType @x9 (Prims.pure_post U_zero Prims.prop))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Pervasives.fsti(502,8-505,38)
             (forall ((@x10 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Pervasives.fsti(502,8-505,38)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Pervasives.fsti(502,8-505,38)
                (ApplyTT @x9 @x10))
               :pattern ((ApplyTT @x9 @x10))
               :qid @query.3))
             ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
             (not
              ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
              (BoxBool_proj_0 (FStar.Pervasives.uu___is_V uu___135 @x1 @x7)))
             ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
             (not
              ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
              (BoxBool_proj_0 (FStar.Pervasives.uu___is_E uu___135 @x1 @x7)))
             ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
             (not
              ;; def=FStar.Pervasives.fsti(501,11-501,13); use=FStar.Pervasives.fsti(502,15-502,17)
              (BoxBool_proj_0 (FStar.Pervasives.uu___is_Err uu___135 @x1 @x7))))
            label_1)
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

; QUERY ID: (FStar.Pervasives.all_bind_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.inversion (Universe Term) Term)
; Equation for FStar.Pervasives.inversion
;;; Fact-ids: Name FStar.Pervasives.inversion; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fst(56,4-56,13); use=FStar.Pervasives.fst(56,4-56,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.inversion @u0 @x1) Prims.l_True)
    :pattern ((FStar.Pervasives.inversion @u0 @x1))
    :qid equation_FStar.Pervasives.inversion))
  :named equation_FStar.Pervasives.inversion))
; inversion interpretation
;;; Fact-ids: Name FStar.Pervasives.inversion; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (Valid (FStar.Pervasives.inversion @u0 @x1))
     (forall ((@x2 Term))
      (! (implies (HasTypeZ @x2 @x1) (HasTypeFuel (SFuel ZFuel) @x2 @x1))
       :pattern ((HasTypeZ @x2 @x1))
       :qid inversion-interp.1)))
    :pattern ((FStar.Pervasives.inversion @u0 @x1))
    :qid inversion-interp))
  :named inversion-interp))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.inversion; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fst(56,4-56,13); use=FStar.Pervasives.fst(56,4-56,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Pervasives.inversion @u0 @x1) Prims.prop))
    :pattern ((FStar.Pervasives.inversion @u0 @x1))
    :qid typing_FStar.Pervasives.inversion))
  :named typing_FStar.Pervasives.inversion))
(push) ;; push{1
; universe local constant
(declare-fun uu___20 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Pervasives.inversion _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let allow_inversion’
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
      (HasType @x0 (Tm_type uu___20))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Pervasives.fst(58,24-58,26)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Pervasives.fsti(576,77-576,88); use=FStar.Pervasives.fst(58,24-58,26)
              (or
               label_2
               ;; def=FStar.Pervasives.fsti(576,77-576,88); use=FStar.Pervasives.fst(58,24-58,26)
               (Valid
                ;; def=FStar.Pervasives.fsti(576,77-576,88); use=FStar.Pervasives.fst(58,24-58,26)
                (FStar.Pervasives.inversion uu___20 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(58,24-58,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(58,24-58,26)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(58,24-58,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(58,24-58,26)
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

; QUERY ID: (FStar.Pervasives.allow_inversion, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (x: FStar.Pervasives.Native.option _). None? x \/ Some? x) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let invertOption’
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
      (HasType @x0 (Tm_type uu___57))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Pervasives.fst(60,21-60,23)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fst(60,21-60,23)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (FStar.Pervasives.Native.option uu___57 @x0))
                 ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fst(60,21-60,23)
                 (or
                  label_2
                  ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fst(60,21-60,23)
                  (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None uu___57 @x0 @x3))
                  ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fst(60,21-60,23)
                  (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some uu___57 @x0 @x3))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(60,21-60,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(60,21-60,23)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(60,21-60,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Pervasives.fst(60,21-60,23)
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

; QUERY ID: (FStar.Pervasives.invertOption, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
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
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 486)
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
  (= (Term_constr_id __@x0) 491)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 486 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 491 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 479 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 480 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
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
(push) ;; push{3
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (b: Type).
;   Prims.hasEq a /\ Prims.hasEq b /\
;   (forall (a: Type) (b: Type). {:pattern Prims.hasEq (FStar.Pervasives.either a b)}
;       Prims.hasEq a /\ Prims.hasEq b ==> Prims.hasEq (FStar.Pervasives.either a b)) ==>
;   (forall (v: a).
;       (* - Failed to prove that the type\n    ‘FStar.Pervasives.either’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq a) /\
;   (forall (v: b).
;       (* - Failed to prove that the type\n    ‘FStar.Pervasives.either’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;       Prims.hasEq b)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Pervasives.either’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
       (Valid
        ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
        (Prims.hasEq uu___36 @x0))
       ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
       (Valid
        ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
        (Prims.hasEq uu___37 @x1))
       ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type uu___36))
           (HasType @x3 (Tm_type uu___37))
           ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
           (Valid
            ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
            (Prims.hasEq uu___36 @x2))
           ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
           (Valid
            ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
            (Prims.hasEq uu___37 @x3)))
          ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
          (Valid
           ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
           (Prims.hasEq (U_max uu___36 uu___37) (FStar.Pervasives.either uu___36 uu___37 @x2 @x3))))
         :pattern
          ((Prims.hasEq (U_max uu___36 uu___37) (FStar.Pervasives.either uu___36 uu___37 @x2 @x3)))
         :qid @query.1)))
      ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
      (and
       ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 @x0)
          ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(585,13-585,14)
          (or
           label_1
           ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
           (Valid
            ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
            (Prims.hasEq uu___36 @x0))))
         :qid @query.2))
       ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 @x1)
          ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(586,13-586,14)
          (or
           label_2
           ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
           (Valid
            ;; def=FStar.Pervasives.fsti(584,0-586,28); use=FStar.Pervasives.fsti(584,0-586,28)
            (Prims.hasEq uu___37 @x1))))
         :qid @query.3))))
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

; QUERY ID: (FStar.Pervasives.either, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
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
(declare-fun Tm_refine_23cb44eefdd591b8edadceae336ac65b (Universe Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 502)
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
  (= (Term_constr_id __@x0) 507)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 502 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 507 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 495 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 496 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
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
; haseq for Tm_refine_23cb44eefdd591b8edadceae336ac65b
;;; Fact-ids: Name FStar.Pervasives.__proj__Inl__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_23cb44eefdd591b8edadceae336ac65b))
  :named haseqTm_refine_23cb44eefdd591b8edadceae336ac65b))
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
;;; Fact-ids: Name FStar.Pervasives.__proj__Inl__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
      ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
      (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_23cb44eefdd591b8edadceae336ac65b))
  :named refinement_interpretation_Tm_refine_23cb44eefdd591b8edadceae336ac65b))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.__proj__Inl__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_23cb44eefdd591b8edadceae336ac65b @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_23cb44eefdd591b8edadceae336ac65b))
  :named refinement_kinding_Tm_refine_23cb44eefdd591b8edadceae336ac65b))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (b: Type) (projectee: _: FStar.Pervasives.either a b {Inl? _}).
;   (* - Could not prove post-condition *) ~(Inl? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Inl__item__v’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       (HasType @x2 (Tm_refine_23cb44eefdd591b8edadceae336ac65b uu___36 uu___37 @x0 @x1))
       ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,10-585,11)
       (not
        ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,10-585,11)
        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___36 uu___37 @x0 @x1 @x2))))
      label_1)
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

; QUERY ID: (FStar.Pervasives.__proj__Inl__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_70aabd74bb0ceaec69e551c22238d966 (Universe Universe Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inr @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inr))
  :named disc_equation_FStar.Pervasives.Inr))
; haseq for Tm_refine_70aabd74bb0ceaec69e551c22238d966
;;; Fact-ids: Name FStar.Pervasives.__proj__Inr__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_70aabd74bb0ceaec69e551c22238d966))
  :named haseqTm_refine_70aabd74bb0ceaec69e551c22238d966))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.__proj__Inr__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
      ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
      (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_70aabd74bb0ceaec69e551c22238d966))
  :named refinement_interpretation_Tm_refine_70aabd74bb0ceaec69e551c22238d966))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.__proj__Inr__item__v; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_70aabd74bb0ceaec69e551c22238d966 @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_70aabd74bb0ceaec69e551c22238d966))
  :named refinement_kinding_Tm_refine_70aabd74bb0ceaec69e551c22238d966))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
; universe local constant
(declare-fun uu___37 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (b: Type) (projectee: _: FStar.Pervasives.either a b {Inr? _}).
;   (* - Could not prove post-condition *) ~(Inr? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Inr__item__v’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_type uu___37))
       (HasType @x2 (Tm_refine_70aabd74bb0ceaec69e551c22238d966 uu___36 uu___37 @x0 @x1))
       ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,10-586,11)
       (not
        ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,10-586,11)
        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___36 uu___37 @x0 @x1 @x2))))
      label_1)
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

; QUERY ID: (FStar.Pervasives.__proj__Inr__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
; uu___ : Type (Type)
(declare-fun x_3060ee6b67e29fddfd75a46d3cfed9f2_1 () Term)
; binder_x_3060ee6b67e29fddfd75a46d3cfed9f2_1
;;; Fact-ids: 
(assert
 (! (HasType x_3060ee6b67e29fddfd75a46d3cfed9f2_1 (Tm_type uu___72))
  :named binder_x_3060ee6b67e29fddfd75a46d3cfed9f2_1))
; uu___ : u167: Prims.unit{Prims.l_False} (u167: Prims.unit{Prims.l_False})
(declare-fun x_b5a692fb53e94161e02ca937fc603fc6_2 () Term)
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fst(62,8-62,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
; binder_x_b5a692fb53e94161e02ca937fc603fc6_2
;;; Fact-ids: 
(assert
 (! (HasType x_b5a692fb53e94161e02ca937fc603fc6_2 Tm_refine_f1ecc6ab6882a651504f328937700647)
  :named binder_x_b5a692fb53e94161e02ca937fc603fc6_2))

(declare-fun FStar.Pervasives.false_elim (Universe Term Term) Term)

; u205: u206: (u207: unit{l_False}){u206 << _} -> a
(declare-fun Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 (Universe) Term)
; kinding_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,26-62,39); use=FStar.Pervasives.fst(62,8-62,39)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
  :named kinding_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,26-62,39); use=FStar.Pervasives.fst(62,8-62,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u2)))
    :qid FStar.Pervasives_pre_typing_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
  :named FStar.Pervasives_pre_typing_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
; interpretation_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,26-62,39); use=FStar.Pervasives.fst(62,8-62,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u1))
     (and
      ;; def=FStar.Pervasives.fst(62,26-62,39); use=FStar.Pervasives.fst(62,8-62,39)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Tm_refine_f1ecc6ab6882a651504f328937700647))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Pervasives_interpretation_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.fst(62,26-62,39); use=FStar.Pervasives.fst(62,8-62,39)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Pervasives_interpretation_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u1)))
    :qid FStar.Pervasives_interpretation_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
  :named FStar.Pervasives_interpretation_Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4))
(declare-fun FStar.Pervasives.false_elim@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,8-62,18); use=FStar.Pervasives.fst(62,8-62,18)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Pervasives.fst(62,8-62,18); use=FStar.Pervasives.fst(62,8-62,18)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Pervasives.false_elim@tok @u0) @x1) @x2)
       (FStar.Pervasives.false_elim @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.false_elim@tok @u0) @x1) @x2))
      :pattern ((FStar.Pervasives.false_elim @u0 @x1 @x2))
      :qid token_correspondence_FStar.Pervasives.false_elim.1))
    :pattern ((FStar.Pervasives.false_elim@tok @u0))
    :qid token_correspondence_FStar.Pervasives.false_elim))
  :named token_correspondence_FStar.Pervasives.false_elim))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,8-62,18); use=FStar.Pervasives.fst(62,8-62,18)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Pervasives.false_elim@tok @u0) (Tm_arrow_c79a97e3ad02ecefdeca83b31dd2f2b4 @u0))
    :pattern ((FStar.Pervasives.false_elim@tok @u0))
    :qid function_token_typing_FStar.Pervasives.false_elim))
  :named function_token_typing_FStar.Pervasives.false_elim))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fst(62,8-62,18); use=FStar.Pervasives.fst(62,8-62,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Tm_refine_f1ecc6ab6882a651504f328937700647))
     (HasType (FStar.Pervasives.false_elim @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.false_elim @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.false_elim))
  :named typing_FStar.Pervasives.false_elim))
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec false_elim’
(push) ;; push{0
; <fuel='2' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert (! (not label_1) :named @query))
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

; QUERY ID: (FStar.Pervasives.false_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
; Encoding query formula : forall (a: Type) (b: Type) (_: Prims.squash (a == b)) (x: a).
;   (* - Could not prove post-condition *) Prims.has_type x b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let coerce_eq’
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
       (HasType @x0 (Tm_type uu___22))
       (HasType @x1 (Tm_type uu___22))
       (HasType @x2 (Tm_refine_5aa920a17995d0f61a4f940906701385 uu___22 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=FStar.Pervasives.fsti(645,55-645,56); use=FStar.Pervasives.fsti(645,66-645,67)
      (or label_1 (HasType @x3 @x1)))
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

; QUERY ID: (FStar.Pervasives.coerce_eq, 1)
; STATUS: unsat
