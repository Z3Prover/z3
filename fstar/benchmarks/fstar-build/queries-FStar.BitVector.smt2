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

(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.nat) (vec: FStar.Seq.Base.seq Prims.bool).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv_t’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.Seq.Base.seq U_zero Prims.bool)))
      ;; def=Prims.fst(90,23-90,30); use=FStar.BitVector.fsti(31,36-31,42)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.BitVector.fsti(31,36-31,42)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.BitVector.fsti(31,36-31,42)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.BitVector.bv_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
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
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;           FStar.Seq.Base.create n false == any_result ==>
;           FStar.Seq.Base.length (FStar.Seq.Base.create n false) = n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let zero_vec’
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
      ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(36,35-36,54)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(36,40-36,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(36,35-36,36)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(36,40-36,54)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(36,47-36,48)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(36,47-36,48)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(36,47-36,48)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(36,40-36,54)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.pos)
           ;; def=FStar.BitVector.fsti(36,40-36,54); use=FStar.BitVector.fsti(36,40-36,54)
           (= @x0 @x1))
          ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(36,40-36,54)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Seq.Base.seq U_zero Prims.bool))
              ;; def=FStar.BitVector.fsti(36,29-36,54); use=FStar.BitVector.fsti(36,40-36,54)
              (= (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)) @x2))
             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(36,40-36,54)
             (or
              label_3
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(36,40-36,54)
              (=
               (FStar.Seq.Base.length
                U_zero
                Prims.bool
                (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))
               @x0)))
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

; QUERY ID: (FStar.BitVector.zero_vec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.upd (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0817137556c8403efcddf9d82e1767c5 (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; haseq for Tm_refine_0817137556c8403efcddf9d82e1767c5
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
  :named haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
; Lemma: FStar.Seq.Base.lemma_len_upd
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x2 @x1)))
     ;; def=FStar.Seq.Base.fsti(119,11-119,42); use=FStar.Seq.Base.fsti(119,11-119,42)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3))
      (FStar.Seq.Base.length @u0 @x1 @x4)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_upd))
  :named lemma_FStar.Seq.Base.lemma_len_upd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x4))
      ;; def=FStar.Seq.Base.fsti(117,54-117,66); use=FStar.Seq.Base.fsti(117,54-117,66)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,4-56,7); use=FStar.Seq.Base.fsti(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.upd))
  :named typing_FStar.Seq.Base.upd))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;           FStar.Seq.Base.create n false == any_result ==>
;           (i < n ==> i < FStar.Seq.Base.length (FStar.Seq.Base.create n false)) /\
;           (forall (any_result: i: Prims.nat{i < n}).
;               i == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                   FStar.Seq.Base.upd (FStar.Seq.Base.create n false) i true == any_result ==>
;                   FStar.Seq.Base.length (FStar.Seq.Base.upd (FStar.Seq.Base.create n false) i true) =
;                   n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elem_vec’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(39,51-39,83)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(39,56-39,83)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(39,51-39,52)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(39,56-39,83)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(39,68-39,69)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(39,68-39,69)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(39,68-39,69)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(39,56-39,83)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=FStar.BitVector.fsti(39,56-39,83); use=FStar.BitVector.fsti(39,56-39,83)
           (= @x0 @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(39,56-39,83)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.Seq.Base.seq U_zero Prims.bool))
              ;; def=FStar.Seq.Base.fsti(56,20-56,21); use=FStar.BitVector.fsti(39,56-39,83)
              (= (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)) @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(39,56-39,83)
             (and
              (implies
               ;; def=FStar.BitVector.fsti(39,31-39,36); use=FStar.BitVector.fsti(39,77-39,78)
               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0))
               ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.BitVector.fsti(39,77-39,78)
               (or
                label_3
                ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=FStar.BitVector.fsti(39,77-39,78)
                (<
                 (BoxInt_proj_0 @x1)
                 (BoxInt_proj_0
                  (FStar.Seq.Base.length
                   U_zero
                   Prims.bool
                   (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(39,56-39,83)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                  ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=FStar.BitVector.fsti(39,56-39,83)
                  (= @x1 @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(39,56-39,83)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.Seq.Base.seq U_zero Prims.bool))
                     ;; def=FStar.BitVector.fsti(39,45-39,83); use=FStar.BitVector.fsti(39,56-39,83)
                     (=
                      (FStar.Seq.Base.upd
                       U_zero
                       Prims.bool
                       (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false))
                       @x1
                       (BoxBool true))
                      @x5))
                    ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(39,56-39,83)
                    (or
                     label_4
                     ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(39,56-39,83)
                     (=
                      (FStar.Seq.Base.length
                       U_zero
                       Prims.bool
                       (FStar.Seq.Base.upd
                        U_zero
                        Prims.bool
                        (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false))
                        @x1
                        (BoxBool true)))
                      @x0)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BitVector.elem_vec, 1)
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
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;           FStar.Seq.Base.create n true == any_result ==>
;           FStar.Seq.Base.length (FStar.Seq.Base.create n true) = n))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ones_vec’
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
      ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(42,35-42,53)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(42,40-42,53)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(42,35-42,36)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(42,40-42,53)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(42,47-42,48)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(42,47-42,48)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(42,47-42,48)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(42,40-42,53)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.pos)
           ;; def=FStar.BitVector.fsti(42,40-42,53); use=FStar.BitVector.fsti(42,40-42,53)
           (= @x0 @x1))
          ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(42,40-42,53)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.Seq.Base.seq U_zero Prims.bool))
              ;; def=FStar.BitVector.fsti(42,29-42,53); use=FStar.BitVector.fsti(42,40-42,53)
              (= (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool true)) @x2))
             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(42,40-42,53)
             (or
              label_3
              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(42,40-42,53)
              (=
               (FStar.Seq.Base.length
                U_zero
                Prims.bool
                (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool true)))
               @x0)))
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

; QUERY ID: (FStar.BitVector.ones_vec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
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
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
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
; haseq for Tm_refine_150c87740acaa31f788a9e84dd5820c2
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))))
    :qid haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero Prims.bool))
      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(31,36-31,50)
      (= (FStar.Seq.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2)))
    :qid refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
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
; n : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; a : FStar.BitVector.bv_t n (FStar.BitVector.bv_t n)
(declare-fun x_258eefc28ab673d68ad6ce5649eeb6c6_1 () Term)
; binder_x_258eefc28ab673d68ad6ce5649eeb6c6_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_258eefc28ab673d68ad6ce5649eeb6c6_1
   (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0))
  :named binder_x_258eefc28ab673d68ad6ce5649eeb6c6_1))
; b : FStar.BitVector.bv_t n (FStar.BitVector.bv_t n)
(declare-fun x_258eefc28ab673d68ad6ce5649eeb6c6_2 () Term)
; binder_x_258eefc28ab673d68ad6ce5649eeb6c6_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_258eefc28ab673d68ad6ce5649eeb6c6_2
   (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0))
  :named binder_x_258eefc28ab673d68ad6ce5649eeb6c6_2))
(declare-fun Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
  :named refinement_kinding_Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.BitVector.bv_t @x2))
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      (or
       ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
       (Valid
        ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 x_f26957a7e62b271a8736230b1e9c83c1_0))
       ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
       (and
        ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
        (Valid
         ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.pos
          Prims.pos
          @x2
          x_f26957a7e62b271a8736230b1e9c83c1_0))
        ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(45,30-48,99)
        (or
         ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
         (Valid
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.BitVector.bv_t @x2)
           (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
           @x3
           x_258eefc28ab673d68ad6ce5649eeb6c6_1))
         ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(45,30-48,99)
         (and
          ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
          (Valid
           ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            @x3
            x_258eefc28ab673d68ad6ce5649eeb6c6_1))
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
          (Valid
           ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            @x1
            x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
  :named refinement_interpretation_Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
; haseq for Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.BitVector.bv_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x0 @x1))))
    :qid haseqTm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
  :named haseqTm_refine_259e28f8dca60ccdfcd9e24768adb5cc))
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)

; a: bv_t n -> b: bv_t n {n << n \/ n === n /\ (a << a \/ a === a /\ b << b)} -> bv_t n
(declare-fun Tm_arrow_6c9a0d403c03217f8e5089cf751f623e () Term)
; kinding_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_6c9a0d403c03217f8e5089cf751f623e (Tm_type U_zero))
  :named kinding_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_6c9a0d403c03217f8e5089cf751f623e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
    :qid FStar.BitVector_pre_typing_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
  :named FStar.BitVector_pre_typing_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
; interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6c9a0d403c03217f8e5089cf751f623e)
     (and
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.pos)
          (HasType @x2 (FStar.BitVector.bv_t @x1))
          (HasType @x3 (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (FStar.BitVector.bv_t @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.BitVector_interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e.1))
      (IsTotFun @x0)
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pos) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.BitVector_interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e.2))
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.BitVector_interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
    :qid FStar.BitVector_interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
  :named FStar.BitVector_interpretation_Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
(declare-fun FStar.BitVector.logand_vec@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.BitVector.logand_vec@tok @x0) @x1) @x2)
     (FStar.BitVector.logand_vec @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.BitVector.logand_vec@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.BitVector.logand_vec))
  :named token_correspondence_FStar.BitVector.logand_vec))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.BitVector.logand_vec@tok Tm_arrow_6c9a0d403c03217f8e5089cf751f623e))
     ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.BitVector.logand_vec@tok @x1) @x2) @x3)
        (FStar.BitVector.logand_vec @x1 @x2 @x3))
       :pattern ((FStar.BitVector.logand_vec @x1 @x2 @x3))
       :qid function_token_typing_FStar.BitVector.logand_vec.1)))
    :pattern ((ApplyTT @x0 FStar.BitVector.logand_vec@tok))
    :qid function_token_typing_FStar.BitVector.logand_vec))
  :named function_token_typing_FStar.BitVector.logand_vec))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_259e28f8dca60ccdfcd9e24768adb5cc @x0 @x1)))
     (HasType (FStar.BitVector.logand_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logand_vec))
  :named typing_FStar.BitVector.logand_vec))
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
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
(declare-fun Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,51-48,61)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.BitVector.bv_t (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,51-48,61)
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,51-48,61)
      (or
       ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
       (Valid
        ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
        (Prims.precedes
         U_zero
         U_zero
         Prims.pos
         Prims.pos
         (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
         x_f26957a7e62b271a8736230b1e9c83c1_0))
       ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,51-48,61)
       (and
        ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,51-48,61)
        (Valid
         ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,51-48,61)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.pos
          Prims.pos
          (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
          x_f26957a7e62b271a8736230b1e9c83c1_0))
        ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(48,51-48,61)
        (or
         ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
         (Valid
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.BitVector.bv_t
            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
           (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            x_258eefc28ab673d68ad6ce5649eeb6c6_1
            (BoxInt 1)
            x_f26957a7e62b271a8736230b1e9c83c1_0)
           x_258eefc28ab673d68ad6ce5649eeb6c6_1))
         ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(48,51-48,61)
         (and
          ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(48,51-48,61)
          (Valid
           ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(48,51-48,61)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.BitVector.bv_t
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            (FStar.Seq.Base.slice
             U_zero
             Prims.bool
             x_258eefc28ab673d68ad6ce5649eeb6c6_1
             (BoxInt 1)
             x_f26957a7e62b271a8736230b1e9c83c1_0)
            x_258eefc28ab673d68ad6ce5649eeb6c6_1))
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
          (Valid
           ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,51-48,61)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.BitVector.bv_t
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            @x1
            x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
    :qid refinement_interpretation_Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
  :named refinement_interpretation_Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
; haseq for Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.BitVector.bv_t (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))))
  :named haseqTm_refine_cdcedea6a04714227dd64c4c5d52fb3d))
; Encoding query formula : (n > 0 ==> n >= 0) /\
; (forall (k: Prims.pure_post (FStar.BitVector.bv_t n)).
;     (forall (x: FStar.BitVector.bv_t n). {:pattern Prims.guard_free (k x)} k x) ==>
;     (n = 1 == true ==>
;       0 < FStar.Seq.Base.length a /\ (FStar.Seq.Base.index a 0 ==> 0 < FStar.Seq.Base.length b) /\
;       (forall (any_result: Prims.bool).
;           (FStar.Seq.Base.index a 0 && FStar.Seq.Base.index b 0) == any_result ==>
;           (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;               FStar.Seq.Base.create 1 (FStar.Seq.Base.index a 0 && FStar.Seq.Base.index b 0) ==
;               any_result ==>
;               FStar.Seq.Base.length (FStar.Seq.Base.create 1
;                     (FStar.Seq.Base.index a 0 && FStar.Seq.Base.index b 0)) =
;               n))) /\
;     (~(n = 1 = true) ==>
;       (forall (b: Prims.bool).
;           n = 1 == b ==>
;           0 < FStar.Seq.Base.length a /\ (FStar.Seq.Base.index a 0 ==> 0 < FStar.Seq.Base.length b) /\
;           (forall (any_result: Prims.bool).
;               (FStar.Seq.Base.index a 0 && FStar.Seq.Base.index b 0) == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                   FStar.Seq.Base.create 1 (FStar.Seq.Base.index a 0 && FStar.Seq.Base.index b 0) ==
;                   any_result ==>
;                   n - 1 > 0 /\
;                   (forall (return_val: Prims.pos).
;                       return_val == n - 1 ==>
;                       (n > 0 ==> n >= 0 /\ 1 <= n && n <= FStar.Seq.Base.length a) /\
;                       (forall (any_result: Prims.pos).
;                           n == any_result ==>
;                           (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                               FStar.Seq.Base.slice a 1 n == any_result ==>
;                               FStar.Seq.Base.length (FStar.Seq.Base.slice a 1 n) = n - 1 /\
;                               (forall (return_val: FStar.BitVector.bv_t (n - 1)).
;                                   return_val == FStar.Seq.Base.slice a 1 n ==>
;                                   FStar.Seq.Base.slice a 1 n == return_val ==>
;                                   (n > 0 ==> n >= 0 /\ 1 <= n && n <= FStar.Seq.Base.length b) /\
;                                   (forall (any_result: Prims.pos).
;                                       n == any_result ==>
;                                       (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                                           FStar.Seq.Base.slice b 1 n == any_result ==>
;                                           FStar.Seq.Base.length (FStar.Seq.Base.slice b 1 n) = n - 1 /\
;                                           (n - 1 << n \/
;                                             n - 1 === n /\
;                                             (FStar.Seq.Base.slice a 1 n << a \/
;                                               FStar.Seq.Base.slice a 1 n === a /\
;                                               FStar.Seq.Base.slice b 1 n << b)) /\
;                                           (forall (return_val:
;                                               b:
;                                               FStar.BitVector.bv_t (n - 1)
;                                                 { n - 1 << n \/
;                                                   n - 1 === n /\
;                                                   (FStar.Seq.Base.slice a 1 n << a \/
;                                                     FStar.Seq.Base.slice a 1 n === a /\ b << b) }).
;                                               return_val == FStar.Seq.Base.slice b 1 n ==>
;                                               FStar.Seq.Base.slice b 1 n == return_val ==>
;                                               (forall (any_result: FStar.BitVector.bv_t (n - 1)).
;                                                   FStar.BitVector.logand_vec (FStar.Seq.Base.slice a
;                                                         1
;                                                         n)
;                                                     (FStar.Seq.Base.slice b 1 n) ==
;                                                   any_result ==>
;                                                   (forall (return_val: FStar.BitVector.bv_t (n - 1))
;                                                     .
;                                                       return_val ==
;                                                       FStar.BitVector.logand_vec (FStar.Seq.Base.slice
;                                                             a
;                                                             1
;                                                             n)
;                                                         (FStar.Seq.Base.slice b 1 n) ==>
;                                                       FStar.BitVector.logand_vec (FStar.Seq.Base.slice
;                                                             a
;                                                             1
;                                                             n)
;                                                         (FStar.Seq.Base.slice b 1 n) ==
;                                                       return_val ==>
;                                                       (forall (any_result:
;                                                           FStar.Seq.Base.seq Prims.bool).
;                                                           FStar.Seq.Base.append (FStar.Seq.Base.create
;                                                                 1
;                                                                 (FStar.Seq.Base.index a 0 &&
;                                                                   FStar.Seq.Base.index b 0))
;                                                             (FStar.BitVector.logand_vec (FStar.Seq.Base.slice
;                                                                     a
;                                                                     1
;                                                                     n)
;                                                                 (FStar.Seq.Base.slice b 1 n)) ==
;                                                           any_result ==>
;                                                           FStar.Seq.Base.length (FStar.Seq.Base.append
;                                                                 (FStar.Seq.Base.create 1
;                                                                     (FStar.Seq.Base.index a 0 &&
;                                                                       FStar.Seq.Base.index b 0))
;                                                                 (FStar.BitVector.logand_vec (FStar.Seq.Base.slice
;                                                                         a
;                                                                         1
;                                                                         n)
;                                                                     (FStar.Seq.Base.slice b 1 n))) =
;                                                           n)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec logand_vec’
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
   (and
    (implies
     ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(46,2-48,99)
     (> (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0)))
     ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,21-45,22)
     (or
      label_1
      ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(46,2-48,99)
      (>= (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0) (BoxInt_proj_0 (BoxInt 0)))))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (Prims.pure_post U_zero (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)))
        ;; def=Prims.fst(368,29-368,90); use=FStar.BitVector.fsti(46,2-48,99)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=FStar.BitVector.fsti(46,2-48,99)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=FStar.BitVector.fsti(46,2-48,99)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.1)))
       ;; def=Prims.fst(355,2-355,39); use=FStar.BitVector.fsti(46,2-48,99)
       (and
        (implies
         ;; def=FStar.BitVector.fsti(46,5-46,10); use=FStar.BitVector.fsti(46,5-46,10)
         (=
          (Prims.op_Equality Prims.int x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
          (BoxBool true))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
         (and
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(47,25-47,26)
          (or
           label_2
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(47,25-47,26)
           (<
            (BoxInt_proj_0 (BoxInt 0))
            (BoxInt_proj_0
             (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_1))))
          (implies
           ;; def=FStar.BitVector.fsti(47,17-47,26); use=FStar.BitVector.fsti(47,17-47,26)
           (BoxBool_proj_0
            (FStar.Seq.Base.index U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_1 (BoxInt 0)))
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(47,38-47,39)
           (or
            label_3
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(47,38-47,39)
            (<
             (BoxInt_proj_0 (BoxInt 0))
             (BoxInt_proj_0
              (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_2)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
          (forall ((@x1 Term))
           (! (implies
             (and
              (HasType @x1 Prims.bool)
              ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
              (=
               (Prims.op_AmpAmp
                (FStar.Seq.Base.index
                 U_zero
                 Prims.bool
                 x_258eefc28ab673d68ad6ce5649eeb6c6_1
                 (BoxInt 0))
                (FStar.Seq.Base.index
                 U_zero
                 Prims.bool
                 x_258eefc28ab673d68ad6ce5649eeb6c6_2
                 (BoxInt 0)))
               @x1))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 (FStar.Seq.Base.seq U_zero Prims.bool))
                 ;; def=FStar.BitVector.fsti(45,49-47,40); use=FStar.BitVector.fsti(46,2-48,99)
                 (=
                  (FStar.Seq.Base.create
                   U_zero
                   Prims.bool
                   (BoxInt 1)
                   (Prims.op_AmpAmp
                    (FStar.Seq.Base.index
                     U_zero
                     Prims.bool
                     x_258eefc28ab673d68ad6ce5649eeb6c6_1
                     (BoxInt 0))
                    (FStar.Seq.Base.index
                     U_zero
                     Prims.bool
                     x_258eefc28ab673d68ad6ce5649eeb6c6_2
                     (BoxInt 0))))
                  @x2))
                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(47,7-47,40)
                (or
                 label_4
                 ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(47,7-47,40)
                 (=
                  (FStar.Seq.Base.length
                   U_zero
                   Prims.bool
                   (FStar.Seq.Base.create
                    U_zero
                    Prims.bool
                    (BoxInt 1)
                    (Prims.op_AmpAmp
                     (FStar.Seq.Base.index
                      U_zero
                      Prims.bool
                      x_258eefc28ab673d68ad6ce5649eeb6c6_1
                      (BoxInt 0))
                     (FStar.Seq.Base.index
                      U_zero
                      Prims.bool
                      x_258eefc28ab673d68ad6ce5649eeb6c6_2
                      (BoxInt 0)))))
                  x_f26957a7e62b271a8736230b1e9c83c1_0)))
               :qid @query.3)))
            :qid @query.2))))
        (implies
         ;; def=Prims.fst(355,19-355,21); use=FStar.BitVector.fsti(46,2-48,99)
         (not
          ;; def=FStar.BitVector.fsti(46,5-46,10); use=FStar.BitVector.fsti(46,5-46,10)
          (=
           (Prims.op_Equality Prims.int x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
           (BoxBool true)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.BitVector.fsti(46,2-48,99)
         (forall ((@x1 Term))
          (! (implies
            (and
             (HasType @x1 Prims.bool)
             ;; def=FStar.BitVector.fsti(46,5-48,99); use=FStar.BitVector.fsti(46,5-48,99)
             (= (Prims.op_Equality Prims.int x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)) @x1))
            ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
            (and
             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(48,33-48,34)
             (or
              label_5
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(48,33-48,34)
              (<
               (BoxInt_proj_0 (BoxInt 0))
               (BoxInt_proj_0
                (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_1))))
             (implies
              ;; def=FStar.BitVector.fsti(48,25-48,34); use=FStar.BitVector.fsti(48,25-48,34)
              (BoxBool_proj_0
               (FStar.Seq.Base.index
                U_zero
                Prims.bool
                x_258eefc28ab673d68ad6ce5649eeb6c6_1
                (BoxInt 0)))
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(48,46-48,47)
              (or
               label_6
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.BitVector.fsti(48,46-48,47)
               (<
                (BoxInt_proj_0 (BoxInt 0))
                (BoxInt_proj_0
                 (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_2)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 Prims.bool)
                 ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                 (=
                  (Prims.op_AmpAmp
                   (FStar.Seq.Base.index
                    U_zero
                    Prims.bool
                    x_258eefc28ab673d68ad6ce5649eeb6c6_1
                    (BoxInt 0))
                   (FStar.Seq.Base.index
                    U_zero
                    Prims.bool
                    x_258eefc28ab673d68ad6ce5649eeb6c6_2
                    (BoxInt 0)))
                  @x2))
                ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.Seq.Base.seq U_zero Prims.bool))
                    ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                    (=
                     (FStar.Seq.Base.create
                      U_zero
                      Prims.bool
                      (BoxInt 1)
                      (Prims.op_AmpAmp
                       (FStar.Seq.Base.index
                        U_zero
                        Prims.bool
                        x_258eefc28ab673d68ad6ce5649eeb6c6_1
                        (BoxInt 0))
                       (FStar.Seq.Base.index
                        U_zero
                        Prims.bool
                        x_258eefc28ab673d68ad6ce5649eeb6c6_2
                        (BoxInt 0))))
                     @x3))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
                   (and
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(48,63-48,70)
                    (or
                     label_7
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(48,63-48,70)
                     (>
                      (BoxInt_proj_0
                       (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.BitVector.fsti(46,2-48,99)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.pos)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.BitVector.fsti(46,2-48,99)
                        (=
                         @x4
                         (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(48,82-48,83)
                         (>
                          (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0)
                          (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.BitVector.fsti(48,82-48,83)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(48,82-48,83)
                          (or
                           label_8
                           ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(48,82-48,83)
                           (>=
                            (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0)
                            (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,82-48,83)
                          (or
                           label_9
                           (BoxBool_proj_0
                            (Prims.op_LessThanOrEqual
                             (BoxInt 1)
                             x_f26957a7e62b271a8736230b1e9c83c1_0)))
                          ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,82-48,83)
                          (or
                           label_10
                           (BoxBool_proj_0
                            (Prims.op_LessThanOrEqual
                             x_f26957a7e62b271a8736230b1e9c83c1_0
                             (FStar.Seq.Base.length
                              U_zero
                              Prims.bool
                              x_258eefc28ab673d68ad6ce5649eeb6c6_1))))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                        (forall ((@x5 Term))
                         (! (implies
                           (and
                            (HasType @x5 Prims.pos)
                            ;; def=FStar.Seq.Base.fsti(64,43-64,44); use=FStar.BitVector.fsti(46,2-48,99)
                            (= x_f26957a7e62b271a8736230b1e9c83c1_0 @x5))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 (FStar.Seq.Base.seq U_zero Prims.bool))
                               ;; def=FStar.BitVector.fsti(45,35-48,84); use=FStar.BitVector.fsti(46,2-48,99)
                               (=
                                (FStar.Seq.Base.slice
                                 U_zero
                                 Prims.bool
                                 x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                 (BoxInt 1)
                                 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                @x6))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
                              (and
                               ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,71-48,84)
                               (or
                                label_11
                                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,71-48,84)
                                (=
                                 (FStar.Seq.Base.length
                                  U_zero
                                  Prims.bool
                                  (FStar.Seq.Base.slice
                                   U_zero
                                   Prims.bool
                                   x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                   (BoxInt 1)
                                   x_f26957a7e62b271a8736230b1e9c83c1_0))
                                 (Prims.op_Subtraction
                                  x_f26957a7e62b271a8736230b1e9c83c1_0
                                  (BoxInt 1))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.BitVector.fsti(46,2-48,99)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x7
                                    (FStar.BitVector.bv_t
                                     (Prims.op_Subtraction
                                      x_f26957a7e62b271a8736230b1e9c83c1_0
                                      (BoxInt 1))))
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.BitVector.fsti(46,2-48,99)
                                   (=
                                    @x7
                                    (FStar.Seq.Base.slice
                                     U_zero
                                     Prims.bool
                                     x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                     (BoxInt 1)
                                     x_f26957a7e62b271a8736230b1e9c83c1_0))
                                   ;; def=FStar.BitVector.fsti(45,30-48,84); use=FStar.BitVector.fsti(46,2-48,99)
                                   (=
                                    (FStar.Seq.Base.slice
                                     U_zero
                                     Prims.bool
                                     x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                     (BoxInt 1)
                                     x_f26957a7e62b271a8736230b1e9c83c1_0)
                                    @x7))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
                                  (and
                                   (implies
                                    ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(48,96-48,97)
                                    (>
                                     (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                     (BoxInt_proj_0 (BoxInt 0)))
                                    ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.BitVector.fsti(48,96-48,97)
                                    (and
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(48,96-48,97)
                                     (or
                                      label_12
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(48,96-48,97)
                                      (>=
                                       (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,96-48,97)
                                     (or
                                      label_13
                                      (BoxBool_proj_0
                                       (Prims.op_LessThanOrEqual
                                        (BoxInt 1)
                                        x_f26957a7e62b271a8736230b1e9c83c1_0)))
                                     ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,96-48,97)
                                     (or
                                      label_14
                                      (BoxBool_proj_0
                                       (Prims.op_LessThanOrEqual
                                        x_f26957a7e62b271a8736230b1e9c83c1_0
                                        (FStar.Seq.Base.length
                                         U_zero
                                         Prims.bool
                                         x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                                   (forall ((@x8 Term))
                                    (! (implies
                                      (and
                                       (HasType @x8 Prims.pos)
                                       ;; def=FStar.Seq.Base.fsti(64,43-64,44); use=FStar.BitVector.fsti(46,2-48,99)
                                       (= x_f26957a7e62b271a8736230b1e9c83c1_0 @x8))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 (FStar.Seq.Base.seq U_zero Prims.bool))
                                          ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                                          (=
                                           (FStar.Seq.Base.slice
                                            U_zero
                                            Prims.bool
                                            x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                            (BoxInt 1)
                                            x_f26957a7e62b271a8736230b1e9c83c1_0)
                                           @x9))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(46,2-48,99)
                                         (and
                                          ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,85-48,98)
                                          (or
                                           label_15
                                           ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,85-48,98)
                                           (=
                                            (FStar.Seq.Base.length
                                             U_zero
                                             Prims.bool
                                             (FStar.Seq.Base.slice
                                              U_zero
                                              Prims.bool
                                              x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                              (BoxInt 1)
                                              x_f26957a7e62b271a8736230b1e9c83c1_0))
                                            (Prims.op_Subtraction
                                             x_f26957a7e62b271a8736230b1e9c83c1_0
                                             (BoxInt 1))))
                                          ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                          (or
                                           label_16
                                           ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                           (Valid
                                            ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                            (Prims.precedes
                                             U_zero
                                             U_zero
                                             Prims.pos
                                             Prims.pos
                                             (Prims.op_Subtraction
                                              x_f26957a7e62b271a8736230b1e9c83c1_0
                                              (BoxInt 1))
                                             x_f26957a7e62b271a8736230b1e9c83c1_0))
                                           ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                           (and
                                            ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,85-48,98)
                                            (Valid
                                             ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(48,85-48,98)
                                             (Prims.op_Equals_Equals_Equals
                                              U_zero
                                              Prims.pos
                                              Prims.pos
                                              (Prims.op_Subtraction
                                               x_f26957a7e62b271a8736230b1e9c83c1_0
                                               (BoxInt 1))
                                              x_f26957a7e62b271a8736230b1e9c83c1_0))
                                            ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                            (or
                                             ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                             (Valid
                                              ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                              (Prims.precedes
                                               U_zero
                                               U_zero
                                               (FStar.BitVector.bv_t
                                                (Prims.op_Subtraction
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0
                                                 (BoxInt 1)))
                                               (FStar.BitVector.bv_t
                                                x_f26957a7e62b271a8736230b1e9c83c1_0)
                                               (FStar.Seq.Base.slice
                                                U_zero
                                                Prims.bool
                                                x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                (BoxInt 1)
                                                x_f26957a7e62b271a8736230b1e9c83c1_0)
                                               x_258eefc28ab673d68ad6ce5649eeb6c6_1))
                                             ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                             (and
                                              ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(48,85-48,98)
                                              (Valid
                                               ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(48,85-48,98)
                                               (Prims.op_Equals_Equals_Equals
                                                U_zero
                                                (FStar.BitVector.bv_t
                                                 (Prims.op_Subtraction
                                                  x_f26957a7e62b271a8736230b1e9c83c1_0
                                                  (BoxInt 1)))
                                                (FStar.BitVector.bv_t
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                (FStar.Seq.Base.slice
                                                 U_zero
                                                 Prims.bool
                                                 x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                 (BoxInt 1)
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                x_258eefc28ab673d68ad6ce5649eeb6c6_1))
                                              ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                              (Valid
                                               ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(48,85-48,98)
                                               (Prims.precedes
                                                U_zero
                                                U_zero
                                                (FStar.BitVector.bv_t
                                                 (Prims.op_Subtraction
                                                  x_f26957a7e62b271a8736230b1e9c83c1_0
                                                  (BoxInt 1)))
                                                (FStar.BitVector.bv_t
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                (FStar.Seq.Base.slice
                                                 U_zero
                                                 Prims.bool
                                                 x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                 (BoxInt 1)
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.BitVector.fsti(46,2-48,99)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x10
                                               Tm_refine_cdcedea6a04714227dd64c4c5d52fb3d)
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.BitVector.fsti(46,2-48,99)
                                              (=
                                               @x10
                                               (FStar.Seq.Base.slice
                                                U_zero
                                                Prims.bool
                                                x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                (BoxInt 1)
                                                x_f26957a7e62b271a8736230b1e9c83c1_0))
                                              ;; def=FStar.BitVector.fsti(45,32-48,98); use=FStar.BitVector.fsti(46,2-48,99)
                                              (=
                                               (FStar.Seq.Base.slice
                                                U_zero
                                                Prims.bool
                                                x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                (BoxInt 1)
                                                x_f26957a7e62b271a8736230b1e9c83c1_0)
                                               @x10))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (FStar.BitVector.bv_t
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1))))
                                                 ;; def=FStar.BitVector.fsti(45,49-48,99); use=FStar.BitVector.fsti(48,50-48,99)
                                                 (=
                                                  (FStar.BitVector.logand_vec
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1))
                                                   (FStar.Seq.Base.slice
                                                    U_zero
                                                    Prims.bool
                                                    x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                    (BoxInt 1)
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                   (FStar.Seq.Base.slice
                                                    U_zero
                                                    Prims.bool
                                                    x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                    (BoxInt 1)
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0))
                                                  @x11))
                                                ;; def=Prims.fst(322,2-322,58); use=FStar.BitVector.fsti(46,2-48,99)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x12
                                                     (FStar.BitVector.bv_t
                                                      (Prims.op_Subtraction
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0
                                                       (BoxInt 1))))
                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.BitVector.fsti(46,2-48,99)
                                                    (=
                                                     @x12
                                                     (FStar.BitVector.logand_vec
                                                      (Prims.op_Subtraction
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0
                                                       (BoxInt 1))
                                                      (FStar.Seq.Base.slice
                                                       U_zero
                                                       Prims.bool
                                                       x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                       (BoxInt 1)
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                      (FStar.Seq.Base.slice
                                                       U_zero
                                                       Prims.bool
                                                       x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                       (BoxInt 1)
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0)))
                                                    ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                                                    (=
                                                     (FStar.BitVector.logand_vec
                                                      (Prims.op_Subtraction
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0
                                                       (BoxInt 1))
                                                      (FStar.Seq.Base.slice
                                                       U_zero
                                                       Prims.bool
                                                       x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                       (BoxInt 1)
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                      (FStar.Seq.Base.slice
                                                       U_zero
                                                       Prims.bool
                                                       x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                       (BoxInt 1)
                                                       x_f26957a7e62b271a8736230b1e9c83c1_0))
                                                     @x12))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(46,2-48,99)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x13
                                                        (FStar.Seq.Base.seq U_zero Prims.bool))
                                                       ;; def=FStar.BitVector.fsti(45,49-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                                                       (=
                                                        (FStar.Seq.Base.append
                                                         U_zero
                                                         Prims.bool
                                                         (FStar.Seq.Base.create
                                                          U_zero
                                                          Prims.bool
                                                          (BoxInt 1)
                                                          (Prims.op_AmpAmp
                                                           (FStar.Seq.Base.index
                                                            U_zero
                                                            Prims.bool
                                                            x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                            (BoxInt 0))
                                                           (FStar.Seq.Base.index
                                                            U_zero
                                                            Prims.bool
                                                            x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                            (BoxInt 0))))
                                                         (FStar.BitVector.logand_vec
                                                          (Prims.op_Subtraction
                                                           x_f26957a7e62b271a8736230b1e9c83c1_0
                                                           (BoxInt 1))
                                                          (FStar.Seq.Base.slice
                                                           U_zero
                                                           Prims.bool
                                                           x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                           (BoxInt 1)
                                                           x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                          (FStar.Seq.Base.slice
                                                           U_zero
                                                           Prims.bool
                                                           x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                           (BoxInt 1)
                                                           x_f26957a7e62b271a8736230b1e9c83c1_0)))
                                                        @x13))
                                                      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,7-48,99)
                                                      (or
                                                       label_17
                                                       ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(48,7-48,99)
                                                       (=
                                                        (FStar.Seq.Base.length
                                                         U_zero
                                                         Prims.bool
                                                         (FStar.Seq.Base.append
                                                          U_zero
                                                          Prims.bool
                                                          (FStar.Seq.Base.create
                                                           U_zero
                                                           Prims.bool
                                                           (BoxInt 1)
                                                           (Prims.op_AmpAmp
                                                            (FStar.Seq.Base.index
                                                             U_zero
                                                             Prims.bool
                                                             x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                             (BoxInt 0))
                                                            (FStar.Seq.Base.index
                                                             U_zero
                                                             Prims.bool
                                                             x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                             (BoxInt 0))))
                                                          (FStar.BitVector.logand_vec
                                                           (Prims.op_Subtraction
                                                            x_f26957a7e62b271a8736230b1e9c83c1_0
                                                            (BoxInt 1))
                                                           (FStar.Seq.Base.slice
                                                            U_zero
                                                            Prims.bool
                                                            x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                            (BoxInt 1)
                                                            x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                           (FStar.Seq.Base.slice
                                                            U_zero
                                                            Prims.bool
                                                            x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                            (BoxInt 1)
                                                            x_f26957a7e62b271a8736230b1e9c83c1_0))))
                                                        x_f26957a7e62b271a8736230b1e9c83c1_0)))
                                                     :qid @query.16)))
                                                  :qid @query.15)))
                                               :qid @query.14)))
                                            :qid @query.13))))
                                        :qid @query.12)))
                                     :qid @query.11))))
                                 :qid @query.10))))
                             :qid @query.9)))
                          :qid @query.8))))
                      :qid @query.7))))
                  :qid @query.6)))
               :qid @query.5))))
           :qid @query.4)))))
      :qid @query))))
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
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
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

; QUERY ID: (FStar.BitVector.logand_vec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Tm_refine_9fb698ad39329945d17d54c0c33c391b (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named refinement_kinding_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.BitVector.bv_t @x2))
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
      (or
       ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
       (Valid
        ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x3))
       ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
       (and
        ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
        (Valid
         ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
         (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x3))
        ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(45,30-48,99)
        (or
         ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
         (Valid
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.BitVector.bv_t @x2)
           (FStar.BitVector.bv_t @x3)
           @x4
           @x5))
         ;; def=FStar.BitVector.fsti(45,30-48,99); use=FStar.BitVector.fsti(45,30-48,99)
         (and
          ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
          (Valid
           ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t @x3)
            @x4
            @x5))
          ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
          (Valid
           ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t @x3)
            @x1
            @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named refinement_interpretation_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
; haseq for Tm_refine_9fb698ad39329945d17d54c0c33c391b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.BitVector.bv_t @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named haseqTm_refine_9fb698ad39329945d17d54c0c33c391b))
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BitVector.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BitVector.bv_t n) (b: FStar.BitVector.bv_t n).
;     (forall (n: Prims.pos).
;         (n > 0 ==> n >= 0) /\
;         (forall (a: FStar.BitVector.bv_t n).
;             (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;             (n > 0 ==> n >= 0) /\
;             (forall (b: FStar.BitVector.bv_t n).
;                 ~(n << n) ==>
;                 n === n ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Type0).
;                         FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0)) /\
;                 (~(a << a) ==>
;                   (n > 0 ==> n >= 0) /\
;                   (forall (any_result: Prims.pos).
;                       n == any_result ==>
;                       (forall (any_result: Type0).
;                           FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0)) /\
;                   (a === a ==>
;                     (n > 0 ==> n >= 0) /\
;                     (forall (any_result: Prims.pos).
;                         n == any_result ==>
;                         (forall (any_result: Type0).
;                             FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0))))))) /\
;     (forall (n: Prims.pos)
;         (a: FStar.BitVector.bv_t n)
;         (b: FStar.BitVector.bv_t n {n << n \/ n === n /\ (a << a \/ a === a /\ b << b)}).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec logand_vec’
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
   ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
   (and
    ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(46,2-48,99)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(46,2-48,99)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BitVector.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(46,2-48,99)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(46,2-48,99)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BitVector.bv_t @x0))
        (HasType @x2 (FStar.BitVector.bv_t @x0)))
       ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
       (and
        ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 Prims.pos)
           ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
             (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
             (or
              label_3
              ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
              (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.BitVector.bv_t @x3))
               ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                 (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                  (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BitVector.fsti(45,21-48,99); use=FStar.BitVector.fsti(45,21-48,99)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.BitVector.bv_t @x3))
                    ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                    (not
                     ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                     (Valid
                      ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                      (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x3 @x0)))
                    ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
                    (Valid
                     ;; def=FStar.BitVector.fsti(45,21-45,22); use=FStar.BitVector.fsti(45,21-45,22)
                     (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x3 @x0)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(45,30-48,99)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                     (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                     (or
                      label_5
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                      (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.pos)
                        ;; def=FStar.BitVector.fsti(31,11-45,22); use=FStar.BitVector.fsti(45,30-48,99)
                        (= @x3 @x6))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 (Tm_type U_zero))
                           ;; def=Prims.fst(214,17-214,18); use=FStar.BitVector.fsti(45,30-48,99)
                           (= (FStar.BitVector.bv_t @x3) @x7)
                           ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.7)))
                      :qid @query.6))
                    (implies
                     ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                     (not
                      ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                      (Valid
                       ;; def=FStar.BitVector.fsti(46,2-48,99); use=FStar.BitVector.fsti(46,2-48,99)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.BitVector.bv_t @x3)
                        (FStar.BitVector.bv_t @x0)
                        @x4
                        @x1)))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(45,30-48,99)
                     (and
                      (implies
                       ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                       (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                       (or
                        label_7
                        ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                        (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.pos)
                          ;; def=FStar.BitVector.fsti(31,11-45,22); use=FStar.BitVector.fsti(45,30-48,99)
                          (= @x3 @x6))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 (Tm_type U_zero))
                             ;; def=Prims.fst(466,14-466,15); use=FStar.BitVector.fsti(45,30-48,99)
                             (= (FStar.BitVector.bv_t @x3) @x7)
                             ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                            (or
                             label_8
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.9)))
                        :qid @query.8))
                      (implies
                       ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
                       (Valid
                        ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.BitVector.fsti(45,30-45,31)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         (FStar.BitVector.bv_t @x3)
                         (FStar.BitVector.bv_t @x0)
                         @x4
                         @x1))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.BitVector.fsti(45,30-48,99)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                         (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                         (or
                          label_9
                          ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                          (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.pos)
                            ;; def=FStar.BitVector.fsti(31,11-45,22); use=FStar.BitVector.fsti(45,30-48,99)
                            (= @x3 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.BitVector.fsti(45,30-48,99)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 (Tm_type U_zero))
                               ;; def=Prims.fst(214,17-214,18); use=FStar.BitVector.fsti(45,30-48,99)
                               (= (FStar.BitVector.bv_t @x3) @x7)
                               ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,40-45,41)
                               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                              (or
                               label_10
                               ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,40-45,41)
                               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                             :qid @query.11)))
                          :qid @query.10))))))))
                  :qid @query.5))))
              :qid @query.4))))
          :qid @query.3))
        ;; def=FStar.BitVector.fsti(45,0-48,99); use=FStar.BitVector.fsti(45,0-48,99)
        (forall ((@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            (HasType @x4 (FStar.BitVector.bv_t @x3))
            (HasType @x5 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x3 @x0 @x4 @x1 @x2))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BitVector.fsti(45,55-45,56)
            (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,55-45,56)
           (or
            label_11
            ;; def=Prims.fst(642,18-642,24); use=FStar.BitVector.fsti(45,55-45,56)
            (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.12))))
      :qid @query.2))))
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

; QUERY ID: (FStar.BitVector.logand_vec, 2)
; STATUS: unsat
