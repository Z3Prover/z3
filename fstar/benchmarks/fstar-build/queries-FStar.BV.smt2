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

(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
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
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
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
; Encoding query formula : forall (n: Prims.nat). (* - Could not prove post-condition *) Prims.hasEq (FStar.BitVector.bv_t n)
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
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fst(22,21-22,29)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fst(22,21-22,29)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fst(22,21-22,29)
        (Prims.hasEq U_zero (FStar.BitVector.bv_t @x0)))))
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

; QUERY ID: (FStar.BV.bv_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv_t (Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
; Equation for FStar.BV.bv_t
;;; Fact-ids: Name FStar.BV.bv_t; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(22,4-22,8); use=FStar.BV.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (= (FStar.BV.bv_t @x0) (FStar.BitVector.bv_t @x0))
    :pattern ((FStar.BV.bv_t @x0))
    :qid equation_FStar.BV.bv_t))
  :named equation_FStar.BV.bv_t))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.BV.bv_t; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(22,4-22,8); use=FStar.BV.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BV.bv_t @x0) Prims.eqtype))
    :pattern ((FStar.BV.bv_t @x0))
    :qid typing_FStar.BV.bv_t))
  :named typing_FStar.BV.bv_t))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos) (m: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (m: Prims.pos) (a: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.int *) m + n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bv_uext’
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
   ;; def=FStar.BV.fsti(60,0-60,57); use=FStar.BV.fsti(60,0-60,57)
   (and
    ;; def=FStar.BV.fsti(60,0-60,57); use=FStar.BV.fsti(60,0-60,57)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(60,34-60,35)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(60,34-60,35)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(60,34-60,35)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(60,0-60,57); use=FStar.BV.fsti(60,0-60,57)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.BV.bv_t @x0)))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(60,49-60,56)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(60,49-60,56)
        (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x0)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bv_uext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (i: Prims.pos) (a: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *)
;   (i > 0 ==> i >= 0) /\
;   (forall (any_result: Prims.pos).
;       i == any_result ==>
;       (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;           FStar.Seq.Base.create i false == any_result ==>
;           (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;               FStar.Seq.Base.append (FStar.Seq.Base.create i false) a == any_result ==>
;               FStar.Seq.Base.length (FStar.Seq.Base.append (FStar.Seq.Base.create i false) a) =
;               i + n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv_uext’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(25,2-25,35)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(25,25-25,26)
        (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(25,25-25,26)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(25,25-25,26)
         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(25,2-25,35)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.BV.fst(25,2-25,35); use=FStar.BV.fst(25,2-25,35)
           (= @x1 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(25,2-25,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.Seq.Base.seq U_zero Prims.bool))
              ;; def=FStar.BV.fst(25,2-25,35); use=FStar.BV.fst(25,2-25,35)
              (= (FStar.Seq.Base.create U_zero Prims.bool @x1 (BoxBool false)) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(25,2-25,35)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (FStar.Seq.Base.seq U_zero Prims.bool))
                 ;; def=FStar.BV.fsti(60,43-60,57); use=FStar.BV.fst(25,2-25,35)
                 (=
                  (FStar.Seq.Base.append
                   U_zero
                   Prims.bool
                   (FStar.Seq.Base.create U_zero Prims.bool @x1 (BoxBool false))
                   @x2)
                  @x5))
                ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BV.fst(25,2-25,35)
                (or
                 label_2
                 ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BV.fst(25,2-25,35)
                 (=
                  (FStar.Seq.Base.length
                   U_zero
                   Prims.bool
                   (FStar.Seq.Base.append
                    U_zero
                    Prims.bool
                    (FStar.Seq.Base.create U_zero Prims.bool @x1 (BoxBool false))
                    @x2))
                  (Prims.op_Addition @x1 @x0))))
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

; QUERY ID: (FStar.BV.bv_uext, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (i: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bv_uext’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(25,2-25,35)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(24,13-24,14)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(25,2-25,35)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bv_uext, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (num: FStar.UInt.uint_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv’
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
   ;; def=FStar.BV.fsti(66,0-66,51); use=FStar.BV.fsti(66,0-66,51)
   (and
    ;; def=FStar.BV.fsti(66,0-66,51); use=FStar.BV.fsti(66,0-66,51)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(66,34-66,35)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(66,34-66,35)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(66,34-66,35)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(66,0-66,51); use=FStar.BV.fsti(66,0-66,51)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(66,49-66,50)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(66,49-66,50)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(66,49-66,50)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (i: Prims.int). i > 0 ==> i >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv’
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
   ;; def=FStar.BV.fst(27,13-27,21); use=FStar.BV.fst(27,13-27,21)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.int)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(27,13-27,21)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(27,13-27,21)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(27,13-27,21)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (vec: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bv2int’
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
   ;; def=FStar.BV.fsti(70,0-70,51); use=FStar.BV.fsti(70,0-70,51)
   (and
    ;; def=FStar.BV.fsti(70,0-70,51); use=FStar.BV.fsti(70,0-70,51)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(70,32-70,33)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(70,32-70,33)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(70,32-70,33)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(70,0-70,51); use=FStar.BV.fsti(70,0-70,51)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(70,49-70,50)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(70,49-70,50)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(70,49-70,50)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bv2int, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (i: Prims.int). i > 0 ==> i >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bv2int’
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
   ;; def=FStar.BV.fst(28,13-28,23); use=FStar.BV.fst(28,13-28,23)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.int)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(28,13-28,23)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(28,13-28,23)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(28,13-28,23)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bv2int, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==>
;                 (forall (any_result: Prims.bool).
;                     a = b == any_result ==>
;                     (forall (any_result: Prims.prop).
;                         a = b == any_result ==>
;                         (n > 0 ==> n >= 0) /\
;                         (forall (any_result: Prims.pos).
;                             n == any_result ==>
;                             (forall (any_result: Type0).
;                                 FStar.UInt.uint_t n == any_result ==>
;                                 Prims.hasEq (FStar.UInt.uint_t n))) /\
;                         (forall (_: Prims.squash (a = b)).
;                             (* - Could not prove post-condition *) n > 0 ==> n >= 0)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_lemma_1’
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
   ;; def=FStar.BV.fsti(72,0-73,66); use=FStar.BV.fsti(72,0-73,66)
   (and
    ;; def=FStar.BV.fsti(72,0-73,66); use=FStar.BV.fsti(72,0-73,66)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(72,0-73,66); use=FStar.BV.fsti(72,0-73,66)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(72,42-72,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(72,0-73,66); use=FStar.BV.fsti(72,0-73,66)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(72,42-72,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(72,0-73,66); use=FStar.BV.fsti(72,0-73,66)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(72,24-73,66)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(72,42-72,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(72,24-73,66)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.BV.fsti(72,24-73,66)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(72,24-73,66)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.BV.fsti(73,22-73,25)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(72,24-73,66)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,22-73,23)
               (or
                label_4
                ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,22-73,23)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,22-73,23)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(72,24-73,66)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(72,24-73,66)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.BV.fsti(72,24-73,66)
                   (= (FStar.UInt.uint_t @x0) @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(72,24-73,66)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.bool)
                      ;; def=Prims.fst(165,9-165,10); use=FStar.BV.fsti(72,24-73,66)
                      (= (Prims.op_Equality (FStar.UInt.uint_t @x0) @x1 @x2) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(72,24-73,66)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.prop)
                         ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.BV.fsti(72,24-73,66)
                         (= (Prims.b2t (Prims.op_Equality (FStar.UInt.uint_t @x0) @x1 @x2)) @x7))
                        ;; def=FStar.BV.fsti(72,24-73,66); use=FStar.BV.fsti(72,24-73,66)
                        (and
                         (implies
                          ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(73,38-73,65)
                          (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(72,42-72,43)
                          (or
                           label_5
                           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(73,38-73,65)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(73,38-73,65)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.pos)
                             ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.BV.fsti(73,38-73,65)
                             (= @x0 @x8))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(73,38-73,65)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 (Tm_type U_zero))
                                ;; def=Prims.fst(556,34-556,40); use=FStar.BV.fsti(73,38-73,65)
                                (= (FStar.UInt.uint_t @x0) @x9))
                               ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,6-73,11)
                               (or
                                label_6
                                ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,38-73,65)
                                (Valid
                                 ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(73,38-73,65)
                                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
                              :qid @query.9)))
                           :qid @query.8))
                         ;; def=FStar.BV.fsti(72,24-73,66); use=FStar.BV.fsti(72,24-73,66)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType
                              @x8
                              (Prims.squash
                               (Prims.b2t (Prims.op_Equality (FStar.UInt.uint_t @x0) @x1 @x2))))
                             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(73,47-73,48)
                             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(73,47-73,48)
                            (or
                             label_7
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(73,47-73,48)
                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.10))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_lemma_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.int2bv (Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.to_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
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
; Equation for FStar.BV.int2bv
;;; Fact-ids: Name FStar.BV.int2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(27,4-27,10); use=FStar.BV.fst(27,4-27,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.int2bv @x0 @x1) (FStar.UInt.to_vec @x0 @x1))
    :pattern ((FStar.BV.int2bv @x0 @x1))
    :qid equation_FStar.BV.int2bv))
  :named equation_FStar.BV.int2bv))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; Equation for fuel-instrumented recursive function: FStar.UInt.to_vec
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (=
      (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.empty U_zero Prims.bool)
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (Prims.op_Division @x2 (BoxInt 2)))
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Equality Prims.int (Prims.op_Modulus @x2 (BoxInt 2)) (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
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
; haseq for Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))))
    :qid haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
; Lemma: FStar.Seq.Base.lemma_eq_elim
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_elim; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
      (Valid
       ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
       (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Seq.Base.fsti(189,14-189,22)
     (= @x2 @x3))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_elim))
  :named lemma_FStar.Seq.Base.lemma_eq_elim))
; Lemma: FStar.Seq.Base.lemma_eq_intro
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_intro; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.Seq.Base.fsti(177,16-177,37)
      (= (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.Seq.Base.fsti(178,18-178,114)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
         ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.Seq.Base.fsti(178,87-178,113)
         (= (FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4)))
        :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
        :qid lemma_FStar.Seq.Base.lemma_eq_intro.1)))
     ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_intro))
  :named lemma_FStar.Seq.Base.lemma_eq_intro))
; Lemma: FStar.Seq.Base.lemma_eq_refl
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_refl; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(183,15-183,25); use=FStar.Seq.Base.fsti(183,15-183,25)
      (= @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_refl))
  :named lemma_FStar.Seq.Base.lemma_eq_refl))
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
; Lemma: FStar.UInt.index_to_vec_ones
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(432,17-434,68); use=FStar.UInt.fsti(432,17-434,68)
     (and
      ;; def=FStar.UInt.fsti(432,18-432,34); use=FStar.UInt.fsti(432,18-432,34)
      (<=
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x0)))
      ;; def=FStar.UInt.fsti(433,10-433,67); use=FStar.UInt.fsti(433,10-433,67)
      (implies
       ;; def=FStar.UInt.fsti(433,11-433,20); use=FStar.UInt.fsti(433,11-433,20)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)))
       ;; def=FStar.UInt.fsti(433,25-433,66); use=FStar.UInt.fsti(433,25-433,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool false)))
      ;; def=FStar.UInt.fsti(434,10-434,67); use=FStar.UInt.fsti(434,10-434,67)
      (implies
       ;; def=FStar.UInt.fsti(434,11-434,21); use=FStar.UInt.fsti(434,11-434,21)
       (<= (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)) (BoxInt_proj_0 @x2))
       ;; def=FStar.UInt.fsti(434,26-434,66); use=FStar.UInt.fsti(434,26-434,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool true)))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
       @x2))
    :qid lemma_FStar.UInt.index_to_vec_ones))
  :named lemma_FStar.UInt.index_to_vec_ones))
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
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(430,47-430,53); use=FStar.UInt.fsti(430,47-430,53)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2)))
    :qid refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (HasType (FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.BV.int2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(27,4-27,10); use=FStar.BV.fst(27,4-27,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.BV.int2bv @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.int2bv @x0 @x1))
    :qid typing_FStar.BV.int2bv))
  :named typing_FStar.BV.int2bv))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.equal; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(166,4-166,9); use=FStar.Seq.Base.fsti(166,4-166,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.equal))
  :named typing_FStar.Seq.Base.equal))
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
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid typing_FStar.UInt.to_vec))
  :named typing_FStar.UInt.to_vec))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (i: Prims.int). i > 0 ==> i >= 0) /\
; (forall (n: Prims.nat)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (p: Prims.pure_post Prims.unit).
;     a = b /\
;     (forall (pure_result: Prims.unit). FStar.BV.int2bv a = FStar.BV.int2bv b ==> p pure_result) ==>
;     a = b /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.equal (FStar.UInt.to_vec a) (FStar.UInt.to_vec b) ==> p pure_result))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_lemma_1’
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
   ;; def=FStar.BV.fst(30,21-30,37); use=FStar.BV.fst(30,21-30,37)
   (and
    ;; def=FStar.BV.fst(30,21-30,37); use=FStar.BV.fst(30,21-30,37)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(30,21-30,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(30,21-30,37)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(30,21-30,37)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fst(30,21-30,37); use=FStar.BV.fst(30,21-30,37)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.BV.fsti(73,22-73,27); use=FStar.BV.fst(30,21-30,37)
        (= @x1 @x2)
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(30,21-30,37)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.unit)
            ;; def=FStar.BV.fsti(73,38-73,65); use=FStar.BV.fst(30,21-30,37)
            (= (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(30,21-30,37)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(30,21-30,37)
            (ApplyTT @x3 @x4)))
          :qid @query.2)))
       ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(30,21-30,37)
       (and
        ;; def=FStar.UInt.fsti(190,18-190,23); use=FStar.BV.fst(30,21-30,37)
        (or
         label_2
         ;; def=FStar.UInt.fsti(190,18-190,23); use=FStar.BV.fst(30,21-30,37)
         (= @x1 @x2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(30,21-30,37)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.unit)
            ;; def=FStar.UInt.fsti(190,34-190,61); use=FStar.BV.fst(30,21-30,37)
            (Valid
             ;; def=FStar.UInt.fsti(190,34-190,61); use=FStar.BV.fst(30,21-30,37)
             (FStar.Seq.Base.equal
              U_zero
              Prims.bool
              (FStar.UInt.to_vec @x0 @x1)
              (FStar.UInt.to_vec @x0 @x2))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(30,21-30,37)
           (or
            label_3
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(30,21-30,37)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(30,21-30,37)
             (ApplyTT @x3 @x4))))
          :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_lemma_1, 2)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (any_result: Prims.bool).
;                 FStar.BV.int2bv a = FStar.BV.int2bv b == any_result ==>
;                 (forall (any_result: Prims.prop).
;                     FStar.BV.int2bv a = FStar.BV.int2bv b == any_result ==>
;                     (n > 0 ==> n >= 0) /\
;                     (forall (_: Prims.squash (FStar.BV.int2bv a = FStar.BV.int2bv b)).
;                         (* - Could not prove post-condition *)
;                         (n > 0 ==> n >= 0) /\
;                         (forall (any_result: Prims.pos).
;                             n == any_result ==>
;                             (forall (any_result: Type0).
;                                 FStar.UInt.uint_t n == any_result ==>
;                                 Prims.hasEq (FStar.UInt.uint_t n)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_lemma_2’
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
   ;; def=FStar.BV.fsti(75,0-76,60); use=FStar.BV.fsti(75,0-76,60)
   (and
    ;; def=FStar.BV.fsti(75,0-76,60); use=FStar.BV.fsti(75,0-76,60)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(75,0-76,60); use=FStar.BV.fsti(75,0-76,60)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(75,42-75,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(75,0-76,60); use=FStar.BV.fsti(75,0-76,60)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(75,42-75,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(75,0-76,60); use=FStar.BV.fsti(75,0-76,60)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(75,24-76,60)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(75,42-75,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(75,24-76,60)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-75,22); use=FStar.BV.fsti(75,24-76,60)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(75,24-76,60)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.eqtype)
               ;; def=Prims.fst(556,31-556,32); use=FStar.BV.fsti(75,24-76,60)
               (= (FStar.BV.bv_t @x0) @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(75,24-76,60)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=Prims.fst(165,9-165,10); use=FStar.BV.fsti(75,24-76,60)
                  (=
                   (Prims.op_Equality
                    (FStar.BV.bv_t @x0)
                    (FStar.BV.int2bv @x0 @x1)
                    (FStar.BV.int2bv @x0 @x2))
                   @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(75,24-76,60)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.prop)
                     ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.BV.fsti(75,24-76,60)
                     (=
                      (Prims.b2t
                       (Prims.op_Equality
                        (FStar.BV.bv_t @x0)
                        (FStar.BV.int2bv @x0 @x1)
                        (FStar.BV.int2bv @x0 @x2)))
                      @x6))
                    ;; def=FStar.BV.fsti(75,24-76,60); use=FStar.BV.fsti(75,24-76,60)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(76,54-76,59)
                      (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
                      (or
                       label_4
                       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(76,54-76,59)
                       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=FStar.BV.fsti(75,24-76,60); use=FStar.BV.fsti(75,24-76,60)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType
                         @x7
                         (Prims.squash
                          (Prims.b2t
                           (Prims.op_Equality
                            (FStar.BV.bv_t @x0)
                            (FStar.BV.int2bv @x0 @x1)
                            (FStar.BV.int2bv @x0 @x2)))))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(76,54-76,59)
                        (and
                         (implies
                          ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(76,54-76,59)
                          (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(75,42-75,43)
                          (or
                           label_5
                           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(76,54-76,59)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(76,54-76,59)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.pos)
                             ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.BV.fsti(76,54-76,59)
                             (= @x0 @x8))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(76,54-76,59)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 (Tm_type U_zero))
                                ;; def=Prims.fst(556,34-556,40); use=FStar.BV.fsti(76,54-76,57)
                                (= (FStar.UInt.uint_t @x0) @x9))
                               ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(76,54-76,55)
                               (or
                                label_6
                                ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(76,54-76,55)
                                (Valid
                                 ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(76,54-76,55)
                                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
                              :qid @query.9)))
                           :qid @query.8))))
                       :qid @query.7))))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4)))
          :qid @query.3))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_lemma_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (i: Prims.int). i > 0 ==> i >= 0) /\
; (forall (n: Prims.nat)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (p: Prims.pure_post Prims.unit).
;     FStar.BV.int2bv a = FStar.BV.int2bv b /\
;     (forall (pure_result: Prims.unit). a = b ==> p pure_result) ==>
;     FStar.Seq.Base.equal (FStar.UInt.to_vec a) (FStar.UInt.to_vec b) /\
;     (forall (pure_result: Prims.unit). a = b ==> p pure_result))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_lemma_2’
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
   ;; def=FStar.BV.fst(31,21-31,37); use=FStar.BV.fst(31,21-31,37)
   (and
    ;; def=FStar.BV.fst(31,21-31,37); use=FStar.BV.fst(31,21-31,37)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(31,21-31,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(31,21-31,37)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(31,21-31,37)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fst(31,21-31,37); use=FStar.BV.fst(31,21-31,37)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.BV.fsti(76,22-76,43); use=FStar.BV.fst(31,21-31,37)
        (= (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(31,21-31,37)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.unit)
            ;; def=FStar.BV.fsti(76,54-76,59); use=FStar.BV.fst(31,21-31,37)
            (= @x1 @x2))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(31,21-31,37)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(31,21-31,37)
            (ApplyTT @x3 @x4)))
          :qid @query.2)))
       ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(31,21-31,37)
       (and
        ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.BV.fst(31,21-31,37)
        (or
         label_2
         ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.BV.fst(31,21-31,37)
         (Valid
          ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.BV.fst(31,21-31,37)
          (FStar.Seq.Base.equal
           U_zero
           Prims.bool
           (FStar.UInt.to_vec @x0 @x1)
           (FStar.UInt.to_vec @x0 @x2))))
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(31,21-31,37)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.unit)
            ;; def=FStar.UInt.fsti(193,56-193,61); use=FStar.BV.fst(31,21-31,37)
            (= @x1 @x2))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(31,21-31,37)
           (or
            label_3
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(31,21-31,37)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(31,21-31,37)
             (ApplyTT @x3 @x4))))
          :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_lemma_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 (! ;; def=FStar.BV.fsti(79,22-79,26); use=FStar.BV.fsti(79,6-79,11)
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
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (vec: FStar.BV.bv_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.inverse_vec_lemma’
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
   ;; def=FStar.BV.fsti(78,0-79,96); use=FStar.BV.fsti(78,0-79,96)
   (and
    ;; def=FStar.BV.fsti(78,0-79,96); use=FStar.BV.fsti(78,0-79,96)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(78,43-78,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(78,43-78,44)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(78,43-78,44)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(78,0-79,96); use=FStar.BV.fsti(78,0-79,96)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(79,37-79,64)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(78,43-78,44)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(79,37-79,64)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.inverse_vec_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv2int (Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.from_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.from_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
; Equation for FStar.BV.bv2int
;;; Fact-ids: Name FStar.BV.bv2int; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(28,4-28,10); use=FStar.BV.fst(28,4-28,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.bv2int @x0 @x1) (FStar.UInt.from_vec @x0 @x1))
    :pattern ((FStar.BV.bv2int @x0 @x1))
    :qid equation_FStar.BV.bv2int))
  :named equation_FStar.BV.bv2int))
; Equation for fuel-instrumented recursive function: FStar.UInt.from_vec
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (BoxInt 0)
        (Prims.op_Addition
         (Prims.op_Star
          (BoxInt 2)
          (FStar.UInt.from_vec.fuel_instrumented
           @u0
           (Prims.op_Subtraction @x1 (BoxInt 1))
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            @x2
            (BoxInt 0)
            (Prims.op_Subtraction @x1 (BoxInt 1)))))
         (let
           ((@lb4 (FStar.Seq.Base.index U_zero Prims.bool @x2 (Prims.op_Subtraction @x1 (BoxInt 1)))))
          (ite (= @lb4 (BoxBool true)) (BoxInt 1) (BoxInt 0))))))))
    :weight 0
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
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
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; Lemma: FStar.UInt.inverse_aux
;;; Fact-ids: Name FStar.UInt.inverse_aux; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(196,33-196,78); use=FStar.UInt.fsti(196,33-196,78)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2))
    :qid lemma_FStar.UInt.inverse_aux))
  :named lemma_FStar.UInt.inverse_aux))
; Lemma: FStar.UInt.inverse_num_lemma
;;; Fact-ids: Name FStar.UInt.inverse_num_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fsti(204,33-204,60)
     (=
      @x1
      (FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1))))
    :pattern
     ((FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_num_lemma))
  :named lemma_FStar.UInt.inverse_num_lemma))
; Lemma: FStar.UInt.inverse_vec_lemma
;;; Fact-ids: Name FStar.UInt.inverse_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
     (Valid
      ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
      (FStar.Seq.Base.equal
       U_zero
       Prims.bool
       @x1
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))))
    :pattern
     ((FStar.UInt.to_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_vec_lemma))
  :named lemma_FStar.UInt.inverse_vec_lemma))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2) (FStar.UInt.uint_t @x1)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BV.bv2int; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(28,4-28,10); use=FStar.BV.fst(28,4-28,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bv2int @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.BV.bv2int @x0 @x1))
    :qid typing_FStar.BV.bv2int))
  :named typing_FStar.BV.bv2int))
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
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid typing_FStar.UInt.from_vec))
  :named typing_FStar.UInt.from_vec))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (i: Prims.int). i > 0 ==> i >= 0) /\
; (forall (n: Prims.nat) (vec: FStar.BitVector.bv_t n) (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). vec = FStar.BV.int2bv (FStar.BV.bv2int vec) ==> p pure_result
;     ) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.equal vec (FStar.UInt.to_vec (FStar.UInt.from_vec vec)) ==> p pure_result))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let inverse_vec_lemma’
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
   ;; def=FStar.BV.fst(32,24-32,43); use=FStar.BV.fst(32,24-32,43)
   (and
    ;; def=FStar.BV.fst(32,24-32,43); use=FStar.BV.fst(32,24-32,43)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(32,24-32,43)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(32,24-32,43)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(32,24-32,43)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fst(32,24-32,43); use=FStar.BV.fst(32,24-32,43)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        (HasType @x1 (FStar.BitVector.bv_t @x0))
        (HasType @x2 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(32,24-32,43)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.unit)
            ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(32,24-32,43)
            (= @x1 (FStar.BV.int2bv @x0 (FStar.BV.bv2int @x0 @x1))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(32,24-32,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(32,24-32,43)
            (ApplyTT @x2 @x3)))
          :qid @query.2)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(32,24-32,43)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.BV.fst(32,24-32,43)
           (Valid
            ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.BV.fst(32,24-32,43)
            (FStar.Seq.Base.equal
             U_zero
             Prims.bool
             @x1
             (FStar.UInt.to_vec @x0 (FStar.UInt.from_vec @x0 @x1)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(32,24-32,43)
          (or
           label_2
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(32,24-32,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(32,24-32,43)
            (ApplyTT @x2 @x3))))
         :qid @query.3)))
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

; QUERY ID: (FStar.BV.inverse_vec_lemma, 2)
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
 (! ;; def=FStar.BV.fsti(82,22-82,26); use=FStar.BV.fsti(82,6-82,11)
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
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (num: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.inverse_num_lemma’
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
   ;; def=FStar.BV.fsti(81,0-84,42); use=FStar.BV.fsti(81,0-84,42)
   (and
    ;; def=FStar.BV.fsti(81,0-84,42); use=FStar.BV.fsti(81,0-84,42)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(81,45-81,46)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(81,45-81,46)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(81,45-81,46)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(81,0-84,42); use=FStar.BV.fsti(81,0-84,42)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(83,15-83,46)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(83,15-83,46)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(81,45-81,46)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(83,15-83,46)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(83,15-83,46)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-53,14); use=FStar.BV.fsti(83,15-83,46)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(83,15-83,46)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.BV.fsti(83,15-83,20)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(83,15-83,18)
              (or
               label_3
               ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(83,15-83,18)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.BV.fsti(83,15-83,18)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.3)))
          :qid @query.2))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.inverse_num_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.BV.inverse_vec_lemma
;;; Fact-ids: Name FStar.BV.inverse_vec_lemma; Namespace FStar.BV
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
     ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(32,4-32,21)
     (= @x1 (FStar.BV.int2bv @x0 (FStar.BV.bv2int @x0 @x1))))
    :pattern ((FStar.BV.int2bv @x0 (FStar.BV.bv2int @x0 @x1)))
    :qid lemma_FStar.BV.inverse_vec_lemma))
  :named lemma_FStar.BV.inverse_vec_lemma))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (i: Prims.int). i > 0 ==> i >= 0) /\
; (forall (n: Prims.nat) (num: FStar.UInt.uint_t n) (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). num = FStar.BV.bv2int (FStar.BV.int2bv num) ==> p pure_result
;     ) ==>
;     (forall (pure_result: Prims.unit).
;         num = FStar.UInt.from_vec (FStar.UInt.to_vec num) ==> p pure_result))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let inverse_num_lemma’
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
   ;; def=FStar.BV.fst(33,24-33,43); use=FStar.BV.fst(33,24-33,43)
   (and
    ;; def=FStar.BV.fst(33,24-33,43); use=FStar.BV.fst(33,24-33,43)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(33,24-33,43)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(33,24-33,43)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(33,24-33,43)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fst(33,24-33,43); use=FStar.BV.fst(33,24-33,43)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.nat)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(33,24-33,43)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.unit)
            ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(33,24-33,43)
            (= @x1 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x1))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(33,24-33,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(33,24-33,43)
            (ApplyTT @x2 @x3)))
          :qid @query.2)))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(33,24-33,43)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.BV.fst(33,24-33,43)
           (= @x1 (FStar.UInt.from_vec @x0 (FStar.UInt.to_vec @x0 @x1))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(33,24-33,43)
          (or
           label_2
           ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(33,24-33,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(33,24-33,43)
            (ApplyTT @x2 @x3))))
         :qid @query.3)))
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

; QUERY ID: (FStar.BV.inverse_num_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun FStar.UInt.zero_extends (Term Term Term) Term)
(declare-fun FStar.UInt.zero_extends_vec (Term Term Term) Term)
; Equation for FStar.BitVector.zero_vec
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.BitVector.zero_vec @x0)
     (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid equation_FStar.BitVector.zero_vec))
  :named equation_FStar.BitVector.zero_vec))
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for FStar.UInt.zero_extends
;;; Fact-ids: Name FStar.UInt.zero_extends; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(606,4-606,16); use=FStar.UInt.fsti(606,4-606,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.zero_extends @x0 @x1 @x2)
     (FStar.UInt.from_vec
      (Prims.op_Addition @x0 @x1)
      (FStar.UInt.zero_extends_vec @x0 @x1 (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.zero_extends @x0 @x1 @x2))
    :qid equation_FStar.UInt.zero_extends))
  :named equation_FStar.UInt.zero_extends))
; Equation for FStar.UInt.zero_extends_vec
;;; Fact-ids: Name FStar.UInt.zero_extends_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(602,4-602,20); use=FStar.UInt.fsti(602,4-602,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.zero_extends_vec @x0 @x1 @x2)
     (FStar.Seq.Base.append U_zero Prims.bool (FStar.BitVector.zero_vec @x1) @x2))
    :pattern ((FStar.UInt.zero_extends_vec @x0 @x1 @x2))
    :qid equation_FStar.UInt.zero_extends_vec))
  :named equation_FStar.UInt.zero_extends_vec))
; Lemma: FStar.UInt.lemma_zero_extends
;;; Fact-ids: Name FStar.UInt.lemma_zero_extends; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(614,8-614,33); use=FStar.UInt.fsti(614,8-614,33)
     (= (FStar.UInt.zero_extends @x0 @x1 @x2) @x2))
    :pattern ((FStar.UInt.zero_extends @x0 @x1 @x2))
    :qid lemma_FStar.UInt.lemma_zero_extends))
  :named lemma_FStar.UInt.lemma_zero_extends))
; Lemma: FStar.UInt.zero_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(242,33-242,64); use=FStar.UInt.fsti(242,33-242,64)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0))
      (FStar.UInt.zero @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0)))
    :qid lemma_FStar.UInt.zero_from_vec_lemma))
  :named lemma_FStar.UInt.zero_from_vec_lemma))
; Lemma: FStar.UInt.zero_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(238,33-238,82); use=FStar.UInt.fsti(238,33-238,82)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.zero_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1))
    :qid lemma_FStar.UInt.zero_to_vec_lemma))
  :named lemma_FStar.UInt.zero_to_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.zero_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid typing_FStar.BitVector.zero_vec))
  :named typing_FStar.BitVector.zero_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name FStar.UInt.zero_extends; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(606,4-606,16); use=FStar.UInt.fsti(606,4-606,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.zero_extends @x0 @x1 @x2) (FStar.UInt.uint_t (Prims.op_Addition @x0 @x1))))
    :pattern ((FStar.UInt.zero_extends @x0 @x1 @x2))
    :qid typing_FStar.UInt.zero_extends))
  :named typing_FStar.UInt.zero_extends))
; free var typing
;;; Fact-ids: Name FStar.UInt.zero_extends_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(602,4-602,20); use=FStar.UInt.fsti(602,4-602,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType
      (FStar.UInt.zero_extends_vec @x0 @x1 @x2)
      (FStar.BitVector.bv_t (Prims.op_Addition @x0 @x1))))
    :pattern ((FStar.UInt.zero_extends_vec @x0 @x1 @x2))
    :qid typing_FStar.UInt.zero_extends_vec))
  :named typing_FStar.UInt.zero_extends_vec))
(push) ;; push{1
(declare-fun label_4 () Bool)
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
 (! ;; def=FStar.BV.fsti(88,4-89,84); use=FStar.BV.fsti(88,4-88,9)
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
; Encoding query formula : (forall (n: Prims.pos) (i: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (i: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     i + n >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == i + n ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t (i + n) == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t (i + n) ==>
;                 FStar.BV.bv_t (i + n) == return_val ==>
;                 i + n > 0 /\
;                 (forall (return_val: Prims.pos).
;                     return_val == i + n ==>
;                     FStar.UInt.size (FStar.UInt.zero_extends i a) (n + i) ==>
;                     FStar.UInt.size (FStar.UInt.zero_extends i a) (i + n))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_bv_uext’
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
   ;; def=FStar.BV.fsti(86,0-89,84); use=FStar.BV.fsti(86,0-89,84)
   (and
    ;; def=FStar.BV.fsti(86,0-89,84); use=FStar.BV.fsti(86,0-89,84)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(87,13-87,14)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(87,13-87,14)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(87,13-87,14)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(86,0-89,84); use=FStar.BV.fsti(86,0-89,84)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 Prims.pos)
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(89,13-89,83)
       (and
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(89,14-89,21)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(89,14-89,21)
         (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x0)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(89,13-89,83)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.nat)
            ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(89,13-89,83)
            (= @x4 (Prims.op_Addition @x1 @x0)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(89,13-89,83)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-60,57); use=FStar.BV.fsti(89,14-89,21)
               (= (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)) @x5))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(89,13-89,83)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(89,13-89,83)
                  (= @x6 (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(89,13-89,83)
                  (= (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)) @x6))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(89,13-89,83)
                 (and
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(89,53-89,60)
                  (or
                   label_3
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(89,53-89,60)
                   (> (BoxInt_proj_0 (Prims.op_Addition @x1 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(89,13-89,83)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.pos)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(89,13-89,83)
                      (= @x7 (Prims.op_Addition @x1 @x0))
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(89,61-89,82)
                      (Valid
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(89,61-89,82)
                       (FStar.UInt.size
                        (FStar.UInt.zero_extends @x0 @x1 @x2)
                        (Prims.op_Addition @x0 @x1))))
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(89,61-89,82)
                     (or
                      label_4
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(89,61-89,82)
                      (Valid
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(89,61-89,82)
                       (FStar.UInt.size
                        (FStar.UInt.zero_extends @x0 @x1 @x2)
                        (Prims.op_Addition @x1 @x0)))))
                    :qid @query.5))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_bv_uext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv_uext (Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.BV.bv_uext
;;; Fact-ids: Name FStar.BV.bv_uext; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(24,4-24,11); use=FStar.BV.fst(24,4-24,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bv_uext @x0 @x1 @x2)
     (FStar.Seq.Base.append
      U_zero
      Prims.bool
      (FStar.Seq.Base.create U_zero Prims.bool @x1 (BoxBool false))
      @x2))
    :pattern ((FStar.BV.bv_uext @x0 @x1 @x2))
    :qid equation_FStar.BV.bv_uext))
  :named equation_FStar.BV.bv_uext))
; free var typing
;;; Fact-ids: Name FStar.BV.bv_uext; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(24,4-24,11); use=FStar.BV.fst(24,4-24,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bv_uext @x0 @x1 @x2) (FStar.BV.bv_t (Prims.op_Addition @x1 @x0))))
    :pattern ((FStar.BV.bv_uext @x0 @x1 @x2))
    :qid typing_FStar.BV.bv_uext))
  :named typing_FStar.BV.bv_uext))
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
(push) ;; push{1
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
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fst(37,4-38,86); use=FStar.BV.fst(38,88-43,4)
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
(declare-fun Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.BV.fst(38,88-43,4)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a))
  :named refinement_kinding_Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.BV.fst(38,88-43,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
      (or
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
        (FStar.UInt.size @x1 @x2))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
        (FStar.UInt.size @x1 (Prims.op_Addition @x3 @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a))
  :named refinement_interpretation_Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a))
; haseq for Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.BV.fst(38,88-43,4)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x0 @x1))))
    :qid haseqTm_refine_14e4c43413d069e544d3c5d8b6d72e9a))
  :named haseqTm_refine_14e4c43413d069e544d3c5d8b6d72e9a))


; Encoding query formula : forall (n: Prims.pos) (i: Prims.pos) (a: FStar.UInt.uint_t n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       i + n >= 0 /\
;       (forall (return_val: Prims.nat).
;           return_val == i + n ==>
;           (forall (any_result: Prims.eqtype).
;               FStar.BV.bv_t (i + n) == any_result ==>
;               (forall (return_val: Prims.eqtype).
;                   return_val == FStar.BV.bv_t (i + n) ==>
;                   FStar.BV.bv_t (i + n) == return_val ==>
;                   i + n > 0 /\
;                   (forall (return_val: Prims.pos).
;                       return_val == i + n ==>
;                       FStar.UInt.size (FStar.UInt.zero_extends i a) (n + i) ==>
;                       FStar.UInt.size (FStar.UInt.zero_extends i a) (i + n)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.BV.bv_uext (FStar.BV.int2bv a) == FStar.BV.int2bv (FStar.UInt.zero_extends i a) ==>
;           p pure_result) ==>
;       (i > 0 ==> i >= 0) /\
;       (forall (any_result: FStar.BitVector.bv_t i).
;           FStar.BitVector.zero_vec == any_result ==>
;           (i > 0 ==> i >= 0) /\
;           (forall (any_result: Prims.pos).
;               i == any_result ==>
;               (forall (any_result: FStar.UInt.uint_t i).
;                   FStar.UInt.from_vec any_result == any_result ==>
;                   (forall (return_val: FStar.UInt.uint_t i).
;                       return_val == FStar.UInt.from_vec any_result ==>
;                       FStar.UInt.from_vec any_result == return_val ==>
;                       (forall (any_result: Prims.prop).
;                           FStar.UInt.from_vec any_result == 0 == any_result ==>
;                           FStar.UInt.from_vec any_result == 0 /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.UInt.from_vec any_result == 0 ==>
;                               (forall (pure_result: Prims.unit).
;                                   FStar.UInt.from_vec (FStar.Seq.Base.append any_result
;                                         (FStar.BV.int2bv a)) =
;                                   FStar.UInt.from_vec any_result * Prims.pow2 n +
;                                   FStar.UInt.from_vec (FStar.BV.int2bv a) ==>
;                                   (forall (x: Prims.int).
;                                       (n > 0 ==> n >= 0) /\ (~(FStar.UInt.size x n) ==> i + n >= 0)) /\
;                                   (forall (any_result: Type0).
;                                       x:
;                                       Prims.int{FStar.UInt.size x n \/ FStar.UInt.size x (i + n)} ==
;                                       any_result ==>
;                                       i + n >= 0 /\
;                                       (forall (return_val: Prims.nat).
;                                           return_val == i + n ==>
;                                           (forall (any_result: FStar.UInt.uint_t (i + n)).
;                                               FStar.UInt.from_vec (FStar.BV.bv_uext (FStar.BV.int2bv
;                                                         a)) ==
;                                               any_result ==>
;                                               (FStar.UInt.size (FStar.UInt.from_vec (FStar.BV.bv_uext
;                                                           (FStar.BV.int2bv a)))
;                                                   (i + n) ==>
;                                                 FStar.UInt.size (FStar.UInt.from_vec (FStar.BV.bv_uext
;                                                           (FStar.BV.int2bv a)))
;                                                   n \/
;                                                 FStar.UInt.size (FStar.UInt.from_vec (FStar.BV.bv_uext
;                                                           (FStar.BV.int2bv a)))
;                                                   (i + n)) /\
;                                               (forall (return_val:
;                                                   x:
;                                                   Prims.int
;                                                     { FStar.UInt.size x n \/
;                                                       FStar.UInt.size x (i + n) }).
;                                                   return_val ==
;                                                   FStar.UInt.from_vec (FStar.BV.bv_uext (FStar.BV.int2bv
;                                                             a)) ==>
;                                                   FStar.UInt.from_vec (FStar.BV.bv_uext (FStar.BV.int2bv
;                                                             a)) ==
;                                                   return_val ==>
;                                                   (FStar.UInt.size a n ==>
;                                                     FStar.UInt.size a n \/ FStar.UInt.size a (i + n)
;                                                   ) /\
;                                                   (forall (any_result: FStar.UInt.uint_t n).
;                                                       a == any_result ==>
;                                                       (forall (any_result: Prims.prop).
;                                                           FStar.UInt.from_vec (FStar.BV.bv_uext (FStar.BV.int2bv
;                                                                     a)) ==
;                                                           a ==
;                                                           any_result ==>
;                                                           FStar.UInt.from_vec (FStar.BV.bv_uext (FStar.BV.int2bv
;                                                                     a)) ==
;                                                           a /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.UInt.from_vec (FStar.BV.bv_uext (
;                                                                       FStar.BV.int2bv a)) ==
;                                                               a ==>
;                                                               (forall (any_result: Prims.unit).
;                                                                   p any_result))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_bv_uext’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.pos) (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.BV.fst(38,88-43,4); use=FStar.BV.fst(38,88-43,4)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(38,14-38,21)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(38,88-43,4)
            (>= (BoxInt_proj_0 (Prims.op_Addition @x1 @x0)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
               (= @x4 (Prims.op_Addition @x1 @x0)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.eqtype)
                  ;; def=FStar.BV.fsti(46,20-60,57); use=FStar.BV.fst(38,88-43,4)
                  (= (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)) @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.eqtype)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
                     (= @x6 (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)))
                     ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(38,88-43,4)
                     (= (FStar.BV.bv_t (Prims.op_Addition @x1 @x0)) @x6))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
                    (and
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(38,53-38,60)
                     (or
                      label_2
                      ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(38,88-43,4)
                      (> (BoxInt_proj_0 (Prims.op_Addition @x1 @x0)) (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.pos)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
                         (= @x7 (Prims.op_Addition @x1 @x0))
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                         (Valid
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                          (FStar.UInt.size
                           (FStar.UInt.zero_extends @x0 @x1 @x2)
                           (Prims.op_Addition @x0 @x1))))
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,61-38,84)
                        (or
                         label_3
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                         (Valid
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                          (FStar.UInt.size
                           (FStar.UInt.zero_extends @x0 @x1 @x2)
                           (Prims.op_Addition @x1 @x0)))))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(38,88-43,4)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=FStar.BV.fst(38,13-38,85); use=FStar.BV.fst(38,88-43,4)
               (or
                label_5
                ;; def=FStar.BV.fst(38,13-38,85); use=FStar.BV.fst(38,88-43,4)
                (=
                 (FStar.BV.bv_uext @x0 @x1 (FStar.BV.int2bv @x0 @x2))
                 (FStar.BV.int2bv (Prims.op_Addition @x1 @x0) (FStar.UInt.zero_extends @x0 @x1 @x2)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(38,88-43,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(38,88-43,4)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(38,88-43,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(38,88-43,4)
                (ApplyTT @x3 @x4)))
             :qid @query.7)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(39,25-39,26)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(39,25-39,26)
            (or
             label_6
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(39,25-39,26)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.BitVector.bv_t @x1))
               ;; def=FStar.BV.fst(39,6-39,26); use=FStar.BV.fst(39,6-39,26)
               (= (FStar.BitVector.zero_vec @x1) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(40,22-40,23)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(40,22-40,23)
                (or
                 label_7
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(40,22-40,23)
                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.pos)
                   ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.BV.fst(38,88-43,4)
                   (= @x1 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.UInt.uint_t @x1))
                      ;; def=FStar.UInt.fsti(185,45-185,55); use=FStar.BV.fst(40,10-40,28)
                      (= (FStar.UInt.from_vec @x1 @x4) @x6))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.UInt.uint_t @x1))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
                         (= @x7 (FStar.UInt.from_vec @x1 @x4))
                         ;; def=Prims.fst(160,41-160,42); use=FStar.BV.fst(38,88-43,4)
                         (= (FStar.UInt.from_vec @x1 @x4) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.prop)
                            ;; def=Prims.fst(620,13-620,14); use=FStar.BV.fst(38,88-43,4)
                            (=
                             (Prims.eq2 U_zero Prims.int (FStar.UInt.from_vec @x1 @x4) (BoxInt 0))
                             @x8))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(40,2-40,8)
                           (and
                            ;; def=FStar.BV.fst(40,9-40,34); use=FStar.BV.fst(40,2-40,8)
                            (or
                             label_8
                             ;; def=FStar.BV.fst(40,9-40,34); use=FStar.BV.fst(40,2-40,8)
                             (= (FStar.UInt.from_vec @x1 @x4) (BoxInt 0)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(40,2-40,8)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.unit)
                                ;; def=FStar.BV.fst(40,9-40,34); use=FStar.BV.fst(40,2-40,8)
                                (= (FStar.UInt.from_vec @x1 @x4) (BoxInt 0)))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(41,4-41,16)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.UInt.fsti(226,8-226,85); use=FStar.BV.fst(41,4-41,16)
                                   (=
                                    (FStar.UInt.from_vec
                                     (Prims.op_Addition @x1 @x0)
                                     (FStar.Seq.Base.append
                                      U_zero
                                      Prims.bool
                                      @x4
                                      (FStar.BV.int2bv @x0 @x2)))
                                    (Prims.op_Addition
                                     (Prims.op_Star (FStar.UInt.from_vec @x1 @x4) (Prims.pow2 @x0))
                                     (FStar.UInt.from_vec @x0 (FStar.BV.int2bv @x0 @x2)))))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
                                  (and
                                   ;; def=FStar.BV.fst(38,88-43,4); use=FStar.BV.fst(38,88-43,4)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (HasType @x11 Prims.int)
                                      ;; def=FStar.BV.fst(35,21-42,29); use=FStar.BV.fst(38,88-43,4)
                                      (and
                                       (implies
                                        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(38,88-43,4)
                                        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(36,13-36,14)
                                        (or
                                         label_9
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(38,88-43,4)
                                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                       (implies
                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                                        (not
                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                                         (Valid
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(38,88-43,4)
                                          (FStar.UInt.size @x11 @x0)))
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(42,22-42,29)
                                        (or
                                         label_10
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(38,88-43,4)
                                         (>=
                                          (BoxInt_proj_0 (Prims.op_Addition @x1 @x0))
                                          (BoxInt_proj_0 (BoxInt 0)))))))
                                     :qid @query.15))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 (Tm_type U_zero))
                                       ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(38,88-43,4)
                                       (= (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a @x0 @x1) @x11))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
                                      (and
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(42,22-42,29)
                                       (or
                                        label_11
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(42,22-42,29)
                                        (>=
                                         (BoxInt_proj_0 (Prims.op_Addition @x1 @x0))
                                         (BoxInt_proj_0 (BoxInt 0))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.nat)
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
                                           (= @x12 (Prims.op_Addition @x1 @x0)))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x13
                                               (FStar.UInt.uint_t (Prims.op_Addition @x1 @x0)))
                                              ;; def=FStar.UInt.fsti(53,22-53,36); use=FStar.BV.fst(38,88-43,4)
                                              (=
                                               (FStar.UInt.from_vec
                                                (Prims.op_Addition @x1 @x0)
                                                (FStar.BV.bv_uext @x0 @x1 (FStar.BV.int2bv @x0 @x2)))
                                               @x13))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
                                             (and
                                              (implies
                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                               (Valid
                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                                (FStar.UInt.size
                                                 (FStar.UInt.from_vec
                                                  (Prims.op_Addition @x1 @x0)
                                                  (FStar.BV.bv_uext
                                                   @x0
                                                   @x1
                                                   (FStar.BV.int2bv @x0 @x2)))
                                                 (Prims.op_Addition @x1 @x0)))
                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                               (or
                                                label_12
                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                                (Valid
                                                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                                 (FStar.UInt.size
                                                  (FStar.UInt.from_vec
                                                   (Prims.op_Addition @x1 @x0)
                                                   (FStar.BV.bv_uext
                                                    @x0
                                                    @x1
                                                    (FStar.BV.int2bv @x0 @x2)))
                                                  @x0))
                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                                (Valid
                                                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,10-42,59)
                                                 (FStar.UInt.size
                                                  (FStar.UInt.from_vec
                                                   (Prims.op_Addition @x1 @x0)
                                                   (FStar.BV.bv_uext
                                                    @x0
                                                    @x1
                                                    (FStar.BV.int2bv @x0 @x2)))
                                                  (Prims.op_Addition @x1 @x0)))))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(38,88-43,4)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x14
                                                   (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a
                                                    @x0
                                                    @x1))
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(38,88-43,4)
                                                  (=
                                                   @x14
                                                   (FStar.UInt.from_vec
                                                    (Prims.op_Addition @x1 @x0)
                                                    (FStar.BV.bv_uext
                                                     @x0
                                                     @x1
                                                     (FStar.BV.int2bv @x0 @x2))))
                                                  ;; def=Prims.fst(160,41-160,42); use=FStar.BV.fst(38,88-43,4)
                                                  (=
                                                   (FStar.UInt.from_vec
                                                    (Prims.op_Addition @x1 @x0)
                                                    (FStar.BV.bv_uext
                                                     @x0
                                                     @x1
                                                     (FStar.BV.int2bv @x0 @x2)))
                                                   @x14))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(38,88-43,4)
                                                 (and
                                                  (implies
                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                   (Valid
                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                    (FStar.UInt.size @x2 @x0))
                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                   (or
                                                    label_13
                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                    (Valid
                                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                     (FStar.UInt.size @x2 @x0))
                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                    (Valid
                                                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(42,63-42,64)
                                                     (FStar.UInt.size
                                                      @x2
                                                      (Prims.op_Addition @x1 @x0)))))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 (FStar.UInt.uint_t @x0))
                                                      ;; def=Prims.fst(160,48-160,49); use=FStar.BV.fst(38,88-43,4)
                                                      (= @x2 @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.prop)
                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.BV.fst(38,88-43,4)
                                                         (=
                                                          (Prims.eq2
                                                           U_zero
                                                           (Tm_refine_14e4c43413d069e544d3c5d8b6d72e9a
                                                            @x0
                                                            @x1)
                                                           (FStar.UInt.from_vec
                                                            (Prims.op_Addition @x1 @x0)
                                                            (FStar.BV.bv_uext
                                                             @x0
                                                             @x1
                                                             (FStar.BV.int2bv @x0 @x2)))
                                                           @x2)
                                                          @x16))
                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(42,2-42,8)
                                                        (and
                                                         ;; def=FStar.BV.fst(42,9-42,65); use=FStar.BV.fst(42,2-42,8)
                                                         (or
                                                          label_14
                                                          ;; def=FStar.BV.fst(42,9-42,65); use=FStar.BV.fst(42,2-42,8)
                                                          (=
                                                           (FStar.UInt.from_vec
                                                            (Prims.op_Addition @x1 @x0)
                                                            (FStar.BV.bv_uext
                                                             @x0
                                                             @x1
                                                             (FStar.BV.int2bv @x0 @x2)))
                                                           @x2))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(42,2-42,8)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.unit)
                                                             ;; def=FStar.BV.fst(42,9-42,65); use=FStar.BV.fst(42,2-42,8)
                                                             (=
                                                              (FStar.UInt.from_vec
                                                               (Prims.op_Addition @x1 @x0)
                                                               (FStar.BV.bv_uext
                                                                @x0
                                                                @x1
                                                                (FStar.BV.int2bv @x0 @x2)))
                                                              @x2))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(38,88-43,4)
                                                            (forall ((@x18 Term))
                                                             (! (implies
                                                               (HasType @x18 Prims.unit)
                                                               ;; def=Prims.fst(419,90-419,102); use=FStar.BV.fst(38,88-43,4)
                                                               (Valid
                                                                ;; def=Prims.fst(419,90-419,102); use=FStar.BV.fst(38,88-43,4)
                                                                (ApplyTT @x3 @x18)))
                                                              :qid @query.23)))
                                                           :qid @query.22))))
                                                       :qid @query.21)))
                                                    :qid @query.20))))
                                                :qid @query.19))))
                                            :qid @query.18)))
                                         :qid @query.17))))
                                     :qid @query.16))))
                                 :qid @query.14)))
                              :qid @query.13))))
                          :qid @query.12)))
                       :qid @query.11)))
                    :qid @query.10)))
                 :qid @query.9))))
             :qid @query.8))))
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

; QUERY ID: (FStar.BV.int2bv_bv_uext, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (i: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_bv_uext’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(38,88-43,4)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(36,13-36,14)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(38,88-43,4)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_bv_uext, 3)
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
; Encoding query formula : forall (n: Prims.pos) (num: Prims.nat).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 n == any_result ==>
;               (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;               (forall (return_val: Prims.nonzero).
;                   return_val == Prims.pow2 n ==>
;                   Prims.pow2 n == return_val ==>
;                   (forall (any_result: Prims.int).
;                       num % Prims.pow2 n == any_result ==> FStar.UInt.size (num % Prims.pow2 n) n)))
;       ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_nat’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(47,47-47,75)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(47,52-47,75)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,47-47,48)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,52-47,75)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(47,52-47,75)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,47-47,48)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,52-47,75)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(47,52-47,75)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.BV.fst(47,52-47,75)
           (= @x0 @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(47,52-47,75)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(47,73-47,74)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,73-47,74)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(47,73-47,74)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(47,52-47,75)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.pos)
               ;; def=Prims.fst(670,14-670,15); use=FStar.BV.fst(47,52-47,75)
               (= @x0 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(47,52-47,75)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.pos)
                  ;; def=Prims.fst(659,23-659,30); use=FStar.BV.fst(47,66-47,74)
                  (= (Prims.pow2 @x0) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(47,52-47,75)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(47,68-47,74)
                   (> (BoxInt_proj_0 (Prims.pow2 @x0)) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.BV.fst(47,68-47,74)
                   (or
                    label_4
                    ;; def=Prims.fst(648,22-648,28); use=FStar.BV.fst(47,68-47,74)
                    (not (= (Prims.pow2 @x0) (BoxInt 0)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(47,52-47,75)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.nonzero)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(47,52-47,75)
                      (= @x5 (Prims.pow2 @x0))
                      ;; def=FStar.BV.fst(47,52-47,75); use=FStar.BV.fst(47,52-47,75)
                      (= (Prims.pow2 @x0) @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(47,52-47,75)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.int)
                         ;; def=FStar.UInt.fsti(181,29-181,37); use=FStar.BV.fst(47,54-47,75)
                         (= (Prims.op_Modulus @x1 (Prims.pow2 @x0)) @x6))
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(47,61-47,75)
                        (or
                         label_5
                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(47,61-47,75)
                         (Valid
                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(47,61-47,75)
                          (FStar.UInt.size (Prims.op_Modulus @x1 (Prims.pow2 @x0)) @x0))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_nat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.int2bv_nat (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
; Equation for FStar.BV.int2bv_nat
;;; Fact-ids: Name FStar.BV.int2bv_nat; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(47,4-47,14); use=FStar.BV.fst(47,4-47,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BV.int2bv_nat @x0 @x1)
     (FStar.UInt.to_vec @x0 (Prims.op_Modulus @x1 (Prims.pow2 @x0))))
    :pattern ((FStar.BV.int2bv_nat @x0 @x1))
    :qid equation_FStar.BV.int2bv_nat))
  :named equation_FStar.BV.int2bv_nat))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name FStar.BV.int2bv_nat; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(47,4-47,14); use=FStar.BV.fst(47,4-47,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 Prims.nat))
     (HasType (FStar.BV.int2bv_nat @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.int2bv_nat @x0 @x1))
    :qid typing_FStar.BV.int2bv_nat))
  :named typing_FStar.BV.int2bv_nat))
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
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fst(50,6-51,52); use=FStar.BV.fst(52,2-54,29)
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
; Encoding query formula : forall (n: Prims.pos) (num: FStar.UInt.uint_t n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Prims.eqtype).
;               FStar.BV.bv_t n == any_result ==>
;               (forall (return_val: Prims.eqtype).
;                   return_val == FStar.BV.bv_t n ==>
;                   FStar.BV.bv_t n == return_val ==> FStar.UInt.size num n ==> num >= 0)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.BV.int2bv_nat num == FStar.BV.int2bv num ==> p pure_result) ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 n == any_result ==>
;               (forall (return_val: Prims.pos).
;                   return_val == Prims.pow2 n ==>
;                   Prims.pow2 n == return_val ==>
;                   (forall (any_result: Prims.bool).
;                       num < Prims.pow2 n == any_result ==>
;                       (forall (any_result: Prims.prop).
;                           num < Prims.pow2 n == any_result ==>
;                           num < Prims.pow2 n /\
;                           (forall (pure_result: Prims.unit).
;                               num < Prims.pow2 n ==>
;                               (FStar.UInt.size num n ==> num >= 0) /\
;                               (forall (any_result: FStar.UInt.uint_t n).
;                                   num == any_result ==>
;                                   (n > 0 ==> n >= 0) /\
;                                   (forall (any_result: Prims.pos).
;                                       n == any_result ==>
;                                       (forall (any_result: Prims.pos).
;                                           Prims.pow2 n == any_result ==>
;                                           num < Prims.pow2 n /\
;                                           (forall (pure_result: Prims.unit).
;                                               num % Prims.pow2 n = num ==>
;                                               (n > 0 ==> n >= 0) /\
;                                               (forall (any_result: Prims.pos).
;                                                   n == any_result ==>
;                                                   (forall (any_result: Prims.pos).
;                                                       Prims.pow2 n == any_result ==>
;                                                       (Prims.pow2 n > 0 ==> Prims.pow2 n <> 0) /\
;                                                       (forall (return_val: Prims.nonzero).
;                                                           return_val == Prims.pow2 n ==>
;                                                           Prims.pow2 n == return_val ==>
;                                                           (forall (any_result: Prims.int).
;                                                               num % Prims.pow2 n == any_result ==>
;                                                               (forall (any_result: Prims.bool).
;                                                                   num % Prims.pow2 n = num ==
;                                                                   any_result ==>
;                                                                   (forall (any_result: Prims.prop).
;                                                                       num % Prims.pow2 n = num ==
;                                                                       any_result ==>
;                                                                       num % Prims.pow2 n = num /\
;                                                                       (forall (pure_result:
;                                                                           Prims.unit).
;                                                                           num % Prims.pow2 n = num ==>
;                                                                           p pure_result)))))))))))))
;                   )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_nat_lemma’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.BV.fst(52,2-54,29); use=FStar.BV.fst(52,2-54,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(52,2-54,29)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(51,28-51,29)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(52,2-54,29)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.pos)
               ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.BV.fst(52,2-54,29)
               (= @x0 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.eqtype)
                  ;; def=FStar.BV.fsti(46,20-46,26); use=FStar.BV.fst(52,2-54,29)
                  (= (FStar.BV.bv_t @x0) @x4))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(52,2-54,29)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.eqtype)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(52,2-54,29)
                     (= @x5 (FStar.BV.bv_t @x0))
                     ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(52,2-54,29)
                     (= (FStar.BV.bv_t @x0) @x5)
                     ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(52,2-54,29)
                     (Valid
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(52,2-54,29)
                      (FStar.UInt.size @x1 @x0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(51,30-51,33)
                    (or
                     label_2
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(52,2-54,29)
                     (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(52,2-54,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(52,2-54,29)
               (or
                label_4
                ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(52,2-54,29)
                (= (FStar.BV.int2bv_nat @x0 @x1) (FStar.BV.int2bv @x0 @x1))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(52,2-54,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(52,2-54,29)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(52,2-54,29)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(52,2-54,29)
                (ApplyTT @x2 @x3)))
             :qid @query.6)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(52,21-52,22)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(52,21-52,22)
            (or
             label_5
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(52,21-52,22)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Prims.pos)
               ;; def=Prims.fst(670,14-670,15); use=FStar.BV.fst(52,2-54,29)
               (= @x0 @x3))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.pos)
                  ;; def=Prims.fst(670,28-670,31); use=FStar.BV.fst(52,16-52,22)
                  (= (Prims.pow2 @x0) @x4))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(52,2-54,29)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.pos)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(52,2-54,29)
                     (= @x5 (Prims.pow2 @x0))
                     ;; def=FStar.BV.fst(52,2-54,29); use=FStar.BV.fst(52,2-54,29)
                     (= (Prims.pow2 @x0) @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.bool)
                        ;; def=Prims.fst(165,9-165,10); use=FStar.BV.fst(52,2-54,29)
                        (= (Prims.op_LessThan @x1 (Prims.pow2 @x0)) @x6))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.prop)
                           ;; def=Prims.fst(620,13-620,14); use=FStar.BV.fst(52,2-54,29)
                           (= (Prims.b2t (Prims.op_LessThan @x1 (Prims.pow2 @x0))) @x7))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(52,2-52,8)
                          (and
                           ;; def=FStar.BV.fst(52,9-52,23); use=FStar.BV.fst(52,2-52,8)
                           (or
                            label_6
                            ;; def=FStar.BV.fst(52,9-52,23); use=FStar.BV.fst(52,2-52,8)
                            (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 @x0))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(52,2-52,8)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.BV.fst(52,9-52,23); use=FStar.BV.fst(52,2-52,8)
                               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 @x0))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
                              (and
                               (implies
                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(53,33-53,36)
                                (Valid
                                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(53,33-53,36)
                                 (FStar.UInt.size @x1 @x0))
                                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(53,33-53,36)
                                (or
                                 label_7
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(53,33-53,36)
                                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 (FStar.UInt.uint_t @x0))
                                   ;; def=FStar.Math.Lemmas.fsti(166,18-166,19); use=FStar.BV.fst(52,2-54,29)
                                   (= @x1 @x9))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
                                  (and
                                   (implies
                                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(53,43-53,44)
                                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(53,43-53,44)
                                    (or
                                     label_8
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(53,43-53,44)
                                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 Prims.pos)
                                       ;; def=Prims.fst(670,14-670,15); use=FStar.BV.fst(52,2-54,29)
                                       (= @x0 @x10))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x11 Prims.pos)
                                          ;; def=FStar.Math.Lemmas.fsti(166,27-166,28); use=FStar.BV.fst(52,2-54,29)
                                          (= (Prims.pow2 @x0) @x11))
                                         ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(53,20-53,32)
                                         (and
                                          ;; def=FStar.Math.Lemmas.fsti(166,52-166,59); use=FStar.BV.fst(53,20-53,32)
                                          (or
                                           label_9
                                           ;; def=FStar.Math.Lemmas.fsti(166,52-166,59); use=FStar.BV.fst(53,20-53,32)
                                           (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.pow2 @x0))))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(53,20-53,32)
                                          (forall ((@x12 Term))
                                           (! (implies
                                             (and
                                              (HasType @x12 Prims.unit)
                                              ;; def=FStar.Math.Lemmas.fsti(166,70-166,81); use=FStar.BV.fst(53,20-53,32)
                                              (= (Prims.op_Modulus @x1 (Prims.pow2 @x0)) @x1))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
                                             (and
                                              (implies
                                               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(54,21-54,22)
                                               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(54,21-54,22)
                                               (or
                                                label_10
                                                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(54,21-54,22)
                                                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                              (forall ((@x13 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x13 Prims.pos)
                                                  ;; def=Prims.fst(670,14-670,15); use=FStar.BV.fst(52,2-54,29)
                                                  (= @x0 @x13))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x14 Prims.pos)
                                                     ;; def=Prims.fst(659,23-659,30); use=FStar.BV.fst(54,14-54,22)
                                                     (= (Prims.pow2 @x0) @x14))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(52,2-54,29)
                                                    (and
                                                     (implies
                                                      ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(54,16-54,22)
                                                      (>
                                                       (BoxInt_proj_0 (Prims.pow2 @x0))
                                                       (BoxInt_proj_0 (BoxInt 0)))
                                                      ;; def=Prims.fst(648,22-648,28); use=FStar.BV.fst(54,16-54,22)
                                                      (or
                                                       label_11
                                                       ;; def=Prims.fst(648,22-648,28); use=FStar.BV.fst(54,16-54,22)
                                                       (not (= (Prims.pow2 @x0) (BoxInt 0)))))
                                                     ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(52,2-54,29)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x15 Prims.nonzero)
                                                         ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(52,2-54,29)
                                                         (= @x15 (Prims.pow2 @x0))
                                                         ;; def=FStar.BV.fst(52,2-54,29); use=FStar.BV.fst(52,2-54,29)
                                                         (= (Prims.pow2 @x0) @x15))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                                        (forall ((@x16 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x16 Prims.int)
                                                            ;; def=FStar.BV.fst(52,2-54,29); use=FStar.BV.fst(52,2-54,29)
                                                            (=
                                                             (Prims.op_Modulus @x1 (Prims.pow2 @x0))
                                                             @x16))
                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                                           (forall ((@x17 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x17 Prims.bool)
                                                               ;; def=Prims.fst(165,9-165,10); use=FStar.BV.fst(52,2-54,29)
                                                               (=
                                                                (Prims.op_Equality
                                                                 Prims.int
                                                                 (Prims.op_Modulus
                                                                  @x1
                                                                  (Prims.pow2 @x0))
                                                                 @x1)
                                                                @x17))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(52,2-54,29)
                                                              (forall ((@x18 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x18 Prims.prop)
                                                                  ;; def=Prims.fst(620,13-620,14); use=FStar.BV.fst(52,2-54,29)
                                                                  (=
                                                                   (Prims.b2t
                                                                    (Prims.op_Equality
                                                                     Prims.int
                                                                     (Prims.op_Modulus
                                                                      @x1
                                                                      (Prims.pow2 @x0))
                                                                     @x1))
                                                                   @x18))
                                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.BV.fst(54,2-54,8)
                                                                 (and
                                                                  ;; def=FStar.BV.fst(54,9-54,29); use=FStar.BV.fst(54,2-54,8)
                                                                  (or
                                                                   label_12
                                                                   ;; def=FStar.BV.fst(54,9-54,29); use=FStar.BV.fst(54,2-54,8)
                                                                   (=
                                                                    (Prims.op_Modulus
                                                                     @x1
                                                                     (Prims.pow2 @x0))
                                                                    @x1))
                                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(54,2-54,8)
                                                                  (forall ((@x19 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x19 Prims.unit)
                                                                      ;; def=FStar.BV.fst(54,9-54,29); use=FStar.BV.fst(54,2-54,8)
                                                                      (=
                                                                       (Prims.op_Modulus
                                                                        @x1
                                                                        (Prims.pow2 @x0))
                                                                       @x1))
                                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(54,2-54,8)
                                                                     (Valid
                                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(54,2-54,8)
                                                                      (ApplyTT @x2 @x19)))
                                                                    :qid @query.23))))
                                                                :qid @query.22)))
                                                             :qid @query.21)))
                                                          :qid @query.20)))
                                                       :qid @query.19))))
                                                   :qid @query.18)))
                                                :qid @query.17))))
                                            :qid @query.16))))
                                        :qid @query.15)))
                                     :qid @query.14))))
                                 :qid @query.13))))
                             :qid @query.12))))
                         :qid @query.11)))
                      :qid @query.10)))
                   :qid @query.9)))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.5))))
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

; QUERY ID: (FStar.BV.int2bv_nat_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_nat_lemma’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(52,2-54,29)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(49,44-49,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(52,2-54,29)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_nat_lemma, 2)
; STATUS: unsat
