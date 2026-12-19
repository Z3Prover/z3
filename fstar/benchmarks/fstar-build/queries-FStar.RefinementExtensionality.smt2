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
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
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
; universe local constant
(declare-fun uu___82 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (t: Type) (r1: (_: t -> Prims.prop)) (r2: (_: t -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     r1 == r2 /\ (forall (pure_result: Prims.unit). x: t{r1 x} == x: t{r2 x} ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let refext0’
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
       (HasType @x0 (Tm_type uu___82))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___82))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___82)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.RefinementExtensionality.fst(7,18-7,28); use=FStar.RefinementExtensionality.fst(8,45-8,47)
          (= @x1 @x2)
          ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(8,45-8,47)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.RefinementExtensionality.fst(8,17-8,41); use=FStar.RefinementExtensionality.fst(8,45-8,47)
              (or
               label_2
               ;; def=FStar.RefinementExtensionality.fst(8,17-8,41); use=FStar.RefinementExtensionality.fst(8,45-8,47)
               (=
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___82 @x1 @x0)
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___82 @x2 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(8,45-8,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(8,45-8,47)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(8,45-8,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(8,45-8,47)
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

; QUERY ID: (FStar.RefinementExtensionality.refext0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.PredicateExtensionality.peq (Universe Term Term Term) Term)
(declare-fun FStar.PredicateExtensionality.predicate (Universe Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 (Term Universe Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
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
; Equation for FStar.PredicateExtensionality.peq
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.PredicateExtensionality.peq))
  :named defn_equation_FStar.PredicateExtensionality.peq))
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
; Equation for FStar.PredicateExtensionality.peq
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
     ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.PredicateExtensionality.fst(23,12-23,28); use=FStar.PredicateExtensionality.fst(23,12-23,28)
        (iff
         ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
          (ApplyTT @x2 @x4))
         ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
          (ApplyTT @x3 @x4))))
       :qid equation_FStar.PredicateExtensionality.peq.1)))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid equation_FStar.PredicateExtensionality.peq))
  :named equation_FStar.PredicateExtensionality.peq))
; Equation for FStar.PredicateExtensionality.predicate
;;; Fact-ids: Name FStar.PredicateExtensionality.predicate; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(20,4-20,13); use=FStar.PredicateExtensionality.fst(20,4-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.PredicateExtensionality.predicate @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((FStar.PredicateExtensionality.predicate @u0 @x1))
    :qid equation_FStar.PredicateExtensionality.predicate))
  :named equation_FStar.PredicateExtensionality.predicate))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named interpretation_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3)))
     ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x1)
        ;; def=FStar.PredicateExtensionality.fst(23,12-23,28); use=FStar.PredicateExtensionality.fst(23,12-23,28)
        (iff
         ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,13-23,17); use=FStar.PredicateExtensionality.fst(23,13-23,17)
          (ApplyTT @x2 @x4))
         ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
         (Valid
          ;; def=FStar.PredicateExtensionality.fst(23,23-23,27); use=FStar.PredicateExtensionality.fst(23,23-23,27)
          (ApplyTT @x3 @x4))))
       :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
  :named l_quant_interp_84ae0c5d4045d5439eee2f7d25cc0de3))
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
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(22,4-22,7); use=FStar.PredicateExtensionality.fst(22,4-22,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PredicateExtensionality.predicate @u0 @x1))
      (HasType @x3 (FStar.PredicateExtensionality.predicate @u0 @x1)))
     (HasType (FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.PredicateExtensionality.peq @u0 @x1 @x2 @x3))
    :qid typing_FStar.PredicateExtensionality.peq))
  :named typing_FStar.PredicateExtensionality.peq))
; free var typing
;;; Fact-ids: Name FStar.PredicateExtensionality.predicate; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(20,4-20,13); use=FStar.PredicateExtensionality.fst(20,4-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.PredicateExtensionality.predicate @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PredicateExtensionality.predicate @u0 @x1))
    :qid typing_FStar.PredicateExtensionality.predicate))
  :named typing_FStar.PredicateExtensionality.predicate))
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
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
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
; typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09
;;; Fact-ids: Name FStar.PredicateExtensionality.peq; Namespace FStar.PredicateExtensionality
(assert
 (! ;; def=FStar.PredicateExtensionality.fst(23,2-23,28); use=FStar.PredicateExtensionality.fst(23,2-23,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6bcf402f2bb9e812571bd108d3a52c09 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
  :named typing_Tm_abs_6bcf402f2bb9e812571bd108d3a52c09))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___194 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; _: t -> Type0
(declare-fun Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f (Term Universe) Term)
; kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(10,22-10,23); use=FStar.RefinementExtensionality.fst(14,13-14,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
     (Tm_type (U_max (U_succ U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1)
       (Tm_type (U_max (U_succ U_zero) @u1))))
    :qid kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named kinding_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(10,22-10,23); use=FStar.RefinementExtensionality.fst(14,13-14,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x2 @u3)))
    :qid FStar.RefinementExtensionality_pre_typing_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.RefinementExtensionality_pre_typing_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
; interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(10,22-10,23); use=FStar.RefinementExtensionality.fst(14,13-14,17)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2))
     (and
      ;; def=FStar.RefinementExtensionality.fst(10,22-10,23); use=FStar.RefinementExtensionality.fst(14,13-14,17)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.RefinementExtensionality_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x1 @u2)))
    :qid FStar.RefinementExtensionality_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
  :named FStar.RefinementExtensionality_interpretation_Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f))
(declare-fun Tm_abs_1bbc23c3571c5dc26d81cde948edf95a (Term Universe) Term)
; typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,11-123,12); use=FStar.RefinementExtensionality.fst(14,13-14,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 @u1)
     (Tm_arrow_3ef3ad219c2eb1752f51044f8b52710f @x0 @u1))
    :pattern ((Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 @u1))
    :qid typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
  :named typing_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
; interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,11-123,12); use=FStar.RefinementExtensionality.fst(14,13-14,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u2) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x1 @u2) @x0))
    :qid interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))
  :named interpretation_Tm_abs_1bbc23c3571c5dc26d81cde948edf95a))










; Encoding query formula : forall (t: Type) (r1: (_: t -> Prims.prop)) (r2: (_: t -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: t). r1 x <==> r2 x) /\
;     (forall (pure_result: Prims.unit). x: t{r1 x} == x: t{r2 x} ==> p pure_result) ==>
;     FStar.PredicateExtensionality.peq r1 r2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalExtensionality.on_domain t r1 ==
;         FStar.FunctionalExtensionality.on_domain t r2 ==>
;         FStar.FunctionalExtensionality.on_domain t r1 ==
;         FStar.FunctionalExtensionality.on_domain t r2 /\
;         (forall (pure_result: Prims.unit). x: t{r1 x} == x: t{r2 x} ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let refext_on_domain’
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
       (HasType @x0 (Tm_type uu___194))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___194))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___194)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.RefinementExtensionality.fst(11,18-11,44); use=FStar.RefinementExtensionality.fst(13,2-14,31)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.RefinementExtensionality.fst(11,29-11,43); use=FStar.RefinementExtensionality.fst(13,2-14,31)
             (iff
              ;; def=FStar.RefinementExtensionality.fst(11,29-11,33); use=FStar.RefinementExtensionality.fst(13,2-14,31)
              (Valid
               ;; def=FStar.RefinementExtensionality.fst(11,29-11,33); use=FStar.RefinementExtensionality.fst(13,2-14,31)
               (ApplyTT @x1 @x4))
              ;; def=FStar.RefinementExtensionality.fst(11,39-11,43); use=FStar.RefinementExtensionality.fst(13,2-14,31)
              (Valid
               ;; def=FStar.RefinementExtensionality.fst(11,39-11,43); use=FStar.RefinementExtensionality.fst(13,2-14,31)
               (ApplyTT @x2 @x4))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(13,2-14,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.RefinementExtensionality.fst(12,17-12,51); use=FStar.RefinementExtensionality.fst(13,2-14,31)
              (or
               label_2
               ;; def=FStar.RefinementExtensionality.fst(12,17-12,51); use=FStar.RefinementExtensionality.fst(13,2-14,31)
               (=
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___194 @x1 @x0)
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___194 @x2 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(13,2-14,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(13,2-14,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(13,2-14,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(13,2-14,31)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.RefinementExtensionality.fst(13,26-13,49)
         (and
          ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=FStar.RefinementExtensionality.fst(13,26-13,49)
          (or
           label_3
           ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=FStar.RefinementExtensionality.fst(13,26-13,49)
           (Valid
            ;; def=FStar.PredicateExtensionality.fst(26,20-26,34); use=FStar.RefinementExtensionality.fst(13,26-13,49)
            (FStar.PredicateExtensionality.peq uu___194 @x0 @x1 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(13,26-13,49)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.PredicateExtensionality.fst(27,14-27,50); use=FStar.RefinementExtensionality.fst(13,26-13,49)
              (=
               (FStar.FunctionalExtensionality.on_domain
                uu___194
                U_zero
                @x0
                (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 uu___194)
                @x1)
               (FStar.FunctionalExtensionality.on_domain
                uu___194
                U_zero
                @x0
                (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 uu___194)
                @x2)))
             ;; def=Prims.fst(409,29-409,97); use=FStar.RefinementExtensionality.fst(14,2-14,9)
             (and
              ;; def=FStar.RefinementExtensionality.fst(7,18-7,28); use=FStar.RefinementExtensionality.fst(14,2-14,9)
              (or
               label_4
               ;; def=FStar.RefinementExtensionality.fst(7,18-7,28); use=FStar.RefinementExtensionality.fst(14,2-14,9)
               (=
                (FStar.FunctionalExtensionality.on_domain
                 uu___194
                 U_zero
                 @x0
                 (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 uu___194)
                 @x1)
                (FStar.FunctionalExtensionality.on_domain
                 uu___194
                 U_zero
                 @x0
                 (Tm_abs_1bbc23c3571c5dc26d81cde948edf95a @x0 uu___194)
                 @x2)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(14,2-14,9)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  ;; def=FStar.RefinementExtensionality.fst(8,17-8,41); use=FStar.RefinementExtensionality.fst(14,2-14,9)
                  (=
                   (Tm_refine_1817f777d5994383ef13cd5575240364 uu___194 @x1 @x0)
                   (Tm_refine_1817f777d5994383ef13cd5575240364 uu___194 @x2 @x0)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(14,2-14,9)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(14,2-14,9)
                  (ApplyTT @x3 @x5)))
                :qid @query.5))))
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

; QUERY ID: (FStar.RefinementExtensionality.refext_on_domain, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___68 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (t: Type) (r1: (_: t -> Prims.prop)) (r2: (_: t -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: t). r1 x <==> r2 x) /\
;     (forall (pure_result: Prims.unit). x: t{r1 x} == x: t{r2 x} ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit) (pure_result: Prims.unit).
;         (forall (x: t). r1 x <==> r2 x) /\
;         (forall (pure_result: Prims.unit).
;             x: t{r1 x} == x: t{r2 x} ==> (forall (any_result: Prims.unit). p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let refext’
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
       (HasType @x0 (Tm_type uu___68))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___68))
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___68)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.RefinementExtensionality.fst(17,18-17,44); use=FStar.RefinementExtensionality.fst(19,2-22,4)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.RefinementExtensionality.fst(17,29-17,43); use=FStar.RefinementExtensionality.fst(19,2-22,4)
             (iff
              ;; def=FStar.RefinementExtensionality.fst(17,29-17,33); use=FStar.RefinementExtensionality.fst(19,2-22,4)
              (Valid
               ;; def=FStar.RefinementExtensionality.fst(17,29-17,33); use=FStar.RefinementExtensionality.fst(19,2-22,4)
               (ApplyTT @x1 @x4))
              ;; def=FStar.RefinementExtensionality.fst(17,39-17,43); use=FStar.RefinementExtensionality.fst(19,2-22,4)
              (Valid
               ;; def=FStar.RefinementExtensionality.fst(17,39-17,43); use=FStar.RefinementExtensionality.fst(19,2-22,4)
               (ApplyTT @x2 @x4))))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(19,2-22,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.RefinementExtensionality.fst(18,17-18,41); use=FStar.RefinementExtensionality.fst(19,2-22,4)
              (or
               label_2
               ;; def=FStar.RefinementExtensionality.fst(18,17-18,41); use=FStar.RefinementExtensionality.fst(19,2-22,4)
               (=
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___68 @x1 @x0)
                (Tm_refine_1817f777d5994383ef13cd5575240364 uu___68 @x2 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(19,2-22,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(19,2-22,4)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(19,2-22,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.RefinementExtensionality.fst(19,2-22,4)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(19,2-19,8)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(20,2-20,8)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 Prims.unit)
               ;; def=Prims.fst(409,29-409,97); use=FStar.RefinementExtensionality.fst(21,2-21,18)
               (and
                ;; def=FStar.RefinementExtensionality.fst(11,18-11,44); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 @x0)
                   ;; def=FStar.RefinementExtensionality.fst(11,29-11,43); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                   (or
                    label_3
                    ;; def=FStar.RefinementExtensionality.fst(11,29-11,43); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                    (iff
                     ;; def=FStar.RefinementExtensionality.fst(11,29-11,33); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                     (Valid
                      ;; def=FStar.RefinementExtensionality.fst(11,29-11,33); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                      (ApplyTT @x1 @x6))
                     ;; def=FStar.RefinementExtensionality.fst(11,39-11,43); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                     (Valid
                      ;; def=FStar.RefinementExtensionality.fst(11,39-11,43); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                      (ApplyTT @x2 @x6)))))
                  :qid @query.6))
                ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.unit)
                    ;; def=FStar.RefinementExtensionality.fst(12,17-12,51); use=FStar.RefinementExtensionality.fst(21,2-21,18)
                    (=
                     (Tm_refine_1817f777d5994383ef13cd5575240364 uu___68 @x1 @x0)
                     (Tm_refine_1817f777d5994383ef13cd5575240364 uu___68 @x2 @x0)))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.RefinementExtensionality.fst(19,2-22,4)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 Prims.unit)
                      ;; def=Prims.fst(419,90-419,102); use=FStar.RefinementExtensionality.fst(19,2-22,4)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.RefinementExtensionality.fst(19,2-22,4)
                       (ApplyTT @x3 @x7)))
                     :qid @query.8)))
                  :qid @query.7))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.RefinementExtensionality.refext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.RefinementExtensionality.ref1 (Term) Term)
(declare-fun FStar.RefinementExtensionality.ref2 (Term) Term)
(declare-fun FStar.RefinementExtensionality.ty1 () Term)
(declare-fun FStar.RefinementExtensionality.ty2 () Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_1e66c61d7b5e99670ce9f75402f82537 () Term)
(declare-fun Tm_refine_7ec73b990e598011a96bebd5250d183d () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for FStar.RefinementExtensionality.ref2
;;; Fact-ids: Name FStar.RefinementExtensionality.ref2; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(26,4-26,8); use=FStar.RefinementExtensionality.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.RefinementExtensionality.ref2 @x0)
     (Prims.l_or
      (Prims.b2t (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0)))
      (Prims.b2t (Prims.op_GreaterThanOrEqual @x0 (BoxInt 1)))))
    :pattern ((FStar.RefinementExtensionality.ref2 @x0))
    :qid defn_equation_FStar.RefinementExtensionality.ref2))
  :named defn_equation_FStar.RefinementExtensionality.ref2))
; Equation for FStar.RefinementExtensionality.ref1
;;; Fact-ids: Name FStar.RefinementExtensionality.ref1; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(25,4-25,8); use=FStar.RefinementExtensionality.fst(25,4-25,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.RefinementExtensionality.ref1 @x0)
     (Prims.b2t (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
    :pattern ((FStar.RefinementExtensionality.ref1 @x0))
    :qid equation_FStar.RefinementExtensionality.ref1))
  :named equation_FStar.RefinementExtensionality.ref1))
; Equation for FStar.RefinementExtensionality.ref2
;;; Fact-ids: Name FStar.RefinementExtensionality.ref2; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(26,4-26,8); use=FStar.RefinementExtensionality.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.RefinementExtensionality.ref2 @x0))
     ;; def=FStar.RefinementExtensionality.fst(26,26-26,42); use=FStar.RefinementExtensionality.fst(26,26-26,42)
     (or
      ;; def=FStar.RefinementExtensionality.fst(26,26-26,32); use=FStar.RefinementExtensionality.fst(26,26-26,32)
      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.RefinementExtensionality.fst(26,36-26,42); use=FStar.RefinementExtensionality.fst(26,36-26,42)
      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 1)))))
    :pattern ((FStar.RefinementExtensionality.ref2 @x0))
    :qid equation_FStar.RefinementExtensionality.ref2))
  :named equation_FStar.RefinementExtensionality.ref2))
; Equation for FStar.RefinementExtensionality.ty1
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! (= FStar.RefinementExtensionality.ty1 Tm_refine_7ec73b990e598011a96bebd5250d183d)
  :named equation_FStar.RefinementExtensionality.ty1))
; Equation for FStar.RefinementExtensionality.ty2
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! (= FStar.RefinementExtensionality.ty2 Tm_refine_1e66c61d7b5e99670ce9f75402f82537)
  :named equation_FStar.RefinementExtensionality.ty2))
; function token typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType FStar.RefinementExtensionality.ty1 (Tm_type U_zero))
  :named function_token_typing_FStar.RefinementExtensionality.ty1))
; function token typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType FStar.RefinementExtensionality.ty2 (Tm_type U_zero))
  :named function_token_typing_FStar.RefinementExtensionality.ty2))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; haseq for Tm_refine_1e66c61d7b5e99670ce9f75402f82537
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_1e66c61d7b5e99670ce9f75402f82537))
; haseq for Tm_refine_7ec73b990e598011a96bebd5250d183d
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7ec73b990e598011a96bebd5250d183d))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_7ec73b990e598011a96bebd5250d183d))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(29,10-29,23); use=FStar.RefinementExtensionality.fst(29,10-29,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1e66c61d7b5e99670ce9f75402f82537)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.RefinementExtensionality.fst(29,16-29,22); use=FStar.RefinementExtensionality.fst(29,16-29,22)
      (Valid
       ;; def=FStar.RefinementExtensionality.fst(29,16-29,22); use=FStar.RefinementExtensionality.fst(29,16-29,22)
       (FStar.RefinementExtensionality.ref2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
    :qid refinement_interpretation_Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
  :named refinement_interpretation_Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
; refinement_interpretation
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(28,10-28,23); use=FStar.RefinementExtensionality.fst(28,10-28,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7ec73b990e598011a96bebd5250d183d)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.RefinementExtensionality.fst(28,16-28,22); use=FStar.RefinementExtensionality.fst(28,16-28,22)
      (Valid
       ;; def=FStar.RefinementExtensionality.fst(28,16-28,22); use=FStar.RefinementExtensionality.fst(28,16-28,22)
       (FStar.RefinementExtensionality.ref1 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7ec73b990e598011a96bebd5250d183d))
    :qid refinement_interpretation_Tm_refine_7ec73b990e598011a96bebd5250d183d))
  :named refinement_interpretation_Tm_refine_7ec73b990e598011a96bebd5250d183d))
; refinement kinding
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType Tm_refine_1e66c61d7b5e99670ce9f75402f82537 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
; refinement kinding
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType Tm_refine_7ec73b990e598011a96bebd5250d183d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7ec73b990e598011a96bebd5250d183d))
; free var typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ref1; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(25,4-25,8); use=FStar.RefinementExtensionality.fst(25,4-25,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.RefinementExtensionality.ref1 @x0) Prims.prop))
    :pattern ((FStar.RefinementExtensionality.ref1 @x0))
    :qid typing_FStar.RefinementExtensionality.ref1))
  :named typing_FStar.RefinementExtensionality.ref1))
; free var typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ref2; Namespace FStar.RefinementExtensionality
(assert
 (! ;; def=FStar.RefinementExtensionality.fst(26,4-26,8); use=FStar.RefinementExtensionality.fst(26,4-26,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.RefinementExtensionality.ref2 @x0) Prims.prop))
    :pattern ((FStar.RefinementExtensionality.ref2 @x0))
    :qid typing_FStar.RefinementExtensionality.ref2))
  :named typing_FStar.RefinementExtensionality.ref2))
; free var typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ty1; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType FStar.RefinementExtensionality.ty1 (Tm_type U_zero))
  :named typing_FStar.RefinementExtensionality.ty1))
; free var typing
;;; Fact-ids: Name FStar.RefinementExtensionality.ty2; Namespace FStar.RefinementExtensionality
(assert
 (! (HasType FStar.RefinementExtensionality.ty2 (Tm_type U_zero))
  :named typing_FStar.RefinementExtensionality.ty2))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : (forall (x: Prims.int).
;     FStar.RefinementExtensionality.ref1 x <==> FStar.RefinementExtensionality.ref2 x) /\
; (forall (pure_result: Prims.unit).
;     x:
;     Prims.int{FStar.RefinementExtensionality.ref1 x} ==
;     x:
;     Prims.int{FStar.RefinementExtensionality.ref2 x} ==>
;     FStar.RefinementExtensionality.ty1 == FStar.RefinementExtensionality.ty2)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let uu___0’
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
   ;; def=Prims.fst(409,29-409,97); use=FStar.RefinementExtensionality.fst(32,2-32,8)
   (and
    ;; def=FStar.RefinementExtensionality.fsti(4,18-4,44); use=FStar.RefinementExtensionality.fst(32,2-32,8)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.int)
       ;; def=FStar.RefinementExtensionality.fsti(4,29-4,43); use=FStar.RefinementExtensionality.fst(32,2-32,8)
       (or
        label_1
        ;; def=FStar.RefinementExtensionality.fsti(4,29-4,43); use=FStar.RefinementExtensionality.fst(32,2-32,8)
        (iff
         ;; def=FStar.RefinementExtensionality.fsti(4,29-4,33); use=FStar.RefinementExtensionality.fst(32,2-32,8)
         (Valid
          ;; def=FStar.RefinementExtensionality.fsti(4,29-4,33); use=FStar.RefinementExtensionality.fst(32,2-32,8)
          (FStar.RefinementExtensionality.ref1 @x0))
         ;; def=FStar.RefinementExtensionality.fsti(4,39-4,43); use=FStar.RefinementExtensionality.fst(32,2-32,8)
         (Valid
          ;; def=FStar.RefinementExtensionality.fsti(4,39-4,43); use=FStar.RefinementExtensionality.fst(32,2-32,8)
          (FStar.RefinementExtensionality.ref2 @x0)))))
      :qid @query))
    ;; def=Prims.fst(409,36-409,97); use=FStar.RefinementExtensionality.fst(32,2-32,8)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.unit)
        ;; def=FStar.RefinementExtensionality.fsti(5,17-5,41); use=FStar.RefinementExtensionality.fst(32,2-32,8)
        (= Tm_refine_7ec73b990e598011a96bebd5250d183d Tm_refine_1e66c61d7b5e99670ce9f75402f82537))
       ;; def=FStar.RefinementExtensionality.fst(33,9-33,21); use=FStar.RefinementExtensionality.fst(33,2-33,8)
       (or
        label_2
        ;; def=FStar.RefinementExtensionality.fst(33,9-33,21); use=FStar.RefinementExtensionality.fst(33,2-33,8)
        (= FStar.RefinementExtensionality.ty1 FStar.RefinementExtensionality.ty2)))
      :qid @query.1))))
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

; QUERY ID: (FStar.RefinementExtensionality.uu___0, 1)
; STATUS: unsat
