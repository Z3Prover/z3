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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Pulse.Lib.PCM.Array.index_t (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Equation for Pulse.Lib.PCM.Array.index_t
;;; Fact-ids: Name Pulse.Lib.PCM.Array.index_t; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(9,4-9,11); use=Pulse.Lib.PCM.Array.fst(9,4-9,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.PCM.Array.index_t @x0) (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x0))
    :pattern ((Pulse.Lib.PCM.Array.index_t @x0))
    :qid equation_Pulse.Lib.PCM.Array.index_t))
  :named equation_Pulse.Lib.PCM.Array.index_t))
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
; haseq for Tm_refine_93e76aebe9b59db6f3bb1c9947027f47
;;; Fact-ids: Name Pulse.Lib.PCM.Array.index_t; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(11,2-11,20); use=Pulse.Lib.PCM.Array.fst(11,2-11,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x0))))
    :qid haseqTm_refine_93e76aebe9b59db6f3bb1c9947027f47))
  :named haseqTm_refine_93e76aebe9b59db6f3bb1c9947027f47))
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
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Array.index_t; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(11,2-11,20); use=Pulse.Lib.PCM.Array.fst(11,2-11,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=Pulse.Lib.PCM.Array.fst(11,11-11,18); use=Pulse.Lib.PCM.Array.fst(11,11-11,18)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x2)))
    :qid refinement_interpretation_Tm_refine_93e76aebe9b59db6f3bb1c9947027f47))
  :named refinement_interpretation_Tm_refine_93e76aebe9b59db6f3bb1c9947027f47))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Array.index_t; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(11,2-11,20); use=Pulse.Lib.PCM.Array.fst(11,2-11,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93e76aebe9b59db6f3bb1c9947027f47 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93e76aebe9b59db6f3bb1c9947027f47))
  :named refinement_kinding_Tm_refine_93e76aebe9b59db6f3bb1c9947027f47))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Array.index_t; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(9,4-9,11); use=Pulse.Lib.PCM.Array.fst(9,4-9,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
     (HasType (Pulse.Lib.PCM.Array.index_t @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.PCM.Array.index_t @x0))
    :qid typing_Pulse.Lib.PCM.Array.index_t))
  :named typing_Pulse.Lib.PCM.Array.index_t))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (elt: Type) (len: FStar.Ghost.erased Prims.nat).
;   (* - Could not prove post-condition *) Prims.hasEq (Pulse.Lib.PCM.Array.index_t len)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let carrier’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
        (Prims.hasEq U_zero (Pulse.Lib.PCM.Array.index_t @x1)))))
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

; QUERY ID: (Pulse.Lib.PCM.Array.carrier, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (elt: Type) (len: FStar.Ghost.erased Prims.nat).
;   (* - Could not prove post-condition *) Prims.hasEq (Pulse.Lib.PCM.Array.index_t len)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(19,15-19,28)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(19,15-19,28)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(19,15-19,28)
        (Prims.hasEq U_zero (Pulse.Lib.PCM.Array.index_t @x1)))))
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

; QUERY ID: (Pulse.Lib.PCM.Array.pcm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Map.contains (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.domain (Universe Term Term Term) Term)
(declare-fun FStar.Map.map_literal (Universe Term Term Term) Term)
(declare-fun FStar.Map.sel (Universe Term Term Term Term) Term)
(declare-fun FStar.Map.t (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Mktuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_b (Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Set.complement (Term Term) Term)
(declare-fun FStar.Set.empty (Term) Term)
(declare-fun FStar.Set.equal (Term Term Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.fractional (Universe Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; _: k -> v
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple2
    (FStar.Pervasives.Native.Mktuple2_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_2 __@x0)))))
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
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named FStar.Map_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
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
; Assumption: FStar.Pervasives.Native.tuple2__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple2))
  :named data_elim_FStar.Pervasives.Native.Mktuple2))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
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
; Equation for Pulse.Lib.PCM.Fraction.fractional
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
     (FStar.Pervasives.Native.option
      @u0
      (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.fractional))
  :named equation_Pulse.Lib.PCM.Fraction.fractional))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Pervasives.Native.Mktuple2 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple2_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple2_@1 @x1))
      (= @x4 (FStar.Pervasives.Native.Mktuple2_@_a @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple2_@_b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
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
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.1))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.2)))
  :named kinding_FStar.Pervasives.Native.tuple2@tok))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,18-81,31); use=FStar.Map.fsti(81,42-81,52)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: FStar.Map.lemma_ContainsDom
;;; Fact-ids: Name FStar.Map.lemma_ContainsDom; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Map.fsti(148,33-148,68); use=FStar.Map.fsti(148,33-148,68)
     (=
      (FStar.Map.contains @u0 @x1 @x2 @x3 @x4)
      (FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3))))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Set.mem @x1 @x4 (FStar.Map.domain @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Map.lemma_ContainsDom))
  :named lemma_FStar.Map.lemma_ContainsDom))
; Lemma: FStar.Map.lemma_map_literal
;;; Fact-ids: Name FStar.Map.lemma_map_literal; Namespace FStar.Map
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u0)))
     ;; def=FStar.Map.fsti(157,10-158,62); use=FStar.Map.fsti(157,10-158,62)
     (and
      ;; def=FStar.Map.fsti(157,11-157,85); use=FStar.Map.fsti(157,11-157,85)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.Map.fsti(157,56-157,84); use=FStar.Map.fsti(157,56-157,84)
         (=
          (FStar.Map.sel @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3) @x4)
          (ApplyTT @x3 @x4)))
        :pattern ((FStar.Map.sel @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3) @x4))
        :qid lemma_FStar.Map.lemma_map_literal.1))
      ;; def=FStar.Map.fsti(158,11-158,61); use=FStar.Map.fsti(158,11-158,61)
      (=
       (FStar.Map.domain @u0 @x1 @x2 (FStar.Map.map_literal @u0 @x1 @x2 @x3))
       (FStar.Set.complement @x1 (FStar.Set.empty @x1)))))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Map.lemma_map_literal))
  :named lemma_FStar.Map.lemma_map_literal))
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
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
; Lemma: FStar.Set.lemma_equal_elim
;;; Fact-ids: Name FStar.Set.lemma_equal_elim; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
      (Valid
       ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
       (FStar.Set.equal @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(106,14-106,24); use=FStar.Set.fsti(106,14-106,24)
     (= @x1 @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_elim))
  :named lemma_FStar.Set.lemma_equal_elim))
; Lemma: FStar.Set.lemma_equal_intro
;;; Fact-ids: Name FStar.Set.lemma_equal_intro; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(100,15-100,46); use=FStar.Set.fsti(100,15-100,46)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(100,26-100,45); use=FStar.Set.fsti(100,26-100,45)
         (= (FStar.Set.mem @x0 @x3 @x1) (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.lemma_equal_intro.1)))
     ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
     (Valid
      ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_intro))
  :named lemma_FStar.Set.lemma_equal_intro))
; Lemma: FStar.Set.lemma_equal_refl
;;; Fact-ids: Name FStar.Set.lemma_equal_refl; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(110,14-110,24); use=FStar.Set.fsti(110,14-110,24)
      (= @x1 @x2))
     ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
     (Valid
      ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_refl))
  :named lemma_FStar.Set.lemma_equal_refl))
; Lemma: FStar.Set.mem_complement
;;; Fact-ids: Name FStar.Set.mem_complement; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(81,12-81,50); use=FStar.Set.fsti(81,12-81,50)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2))
      (Prims.op_Negation (FStar.Set.mem @x0 @x1 @x2))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.complement @x0 @x2)))
    :qid lemma_FStar.Set.mem_complement))
  :named lemma_FStar.Set.mem_complement))
; Lemma: FStar.Set.mem_empty
;;; Fact-ids: Name FStar.Set.mem_empty; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (not (BoxBool_proj_0 (FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))
    :qid lemma_FStar.Set.mem_empty))
  :named lemma_FStar.Set.mem_empty))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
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
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@0 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@1 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_1
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_2
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_a
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_b
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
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
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple2))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple2))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.Native.tuple2@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple2@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Map.contains; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(51,4-51,12); use=FStar.Map.fsti(51,4-51,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.contains @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Map.contains @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.contains))
  :named typing_FStar.Map.contains))
; free var typing
;;; Fact-ids: Name FStar.Map.domain; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(48,4-48,10); use=FStar.Map.fsti(48,4-48,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2)))
     (HasType (FStar.Map.domain @u0 @x1 @x2 @x3) (FStar.Set.set @x1)))
    :pattern ((FStar.Map.domain @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.domain))
  :named typing_FStar.Map.domain))
; free var typing
;;; Fact-ids: Name FStar.Map.map_literal; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(81,4-81,15); use=FStar.Map.fsti(81,4-81,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u0)))
     (HasType (FStar.Map.map_literal @u0 @x1 @x2 @x3) (FStar.Map.t @u0 @x1 @x2)))
    :pattern ((FStar.Map.map_literal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Map.map_literal))
  :named typing_FStar.Map.map_literal))
; free var typing
;;; Fact-ids: Name FStar.Map.sel; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(39,4-39,7); use=FStar.Map.fsti(39,4-39,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.Map.t @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Map.sel @u0 @x1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Map.sel @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Map.sel))
  :named typing_FStar.Map.sel))
; free var typing
;;; Fact-ids: Name FStar.Map.t; Namespace FStar.Map
(assert
 (! ;; def=FStar.Map.fsti(35,4-35,5); use=FStar.Map.fsti(35,4-35,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)))
     (HasType (FStar.Map.t @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.Map.t @u0 @x1 @x2))
    :qid typing_FStar.Map.t))
  :named typing_FStar.Map.t))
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
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
;;; Fact-ids: Name FStar.Set.complement; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(41,4-41,14); use=FStar.Set.fsti(41,4-41,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Set.set @x0)))
     (HasType (FStar.Set.complement @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.complement @x0 @x1))
    :qid typing_FStar.Set.complement))
  :named typing_FStar.Set.complement))
; free var typing
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(33,4-33,9); use=FStar.Set.fsti(33,4-33,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.empty @x0) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid typing_FStar.Set.empty))
  :named typing_FStar.Set.empty))
; free var typing
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(24,4-24,9); use=FStar.Set.fsti(24,4-24,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid typing_FStar.Set.equal))
  :named typing_FStar.Set.equal))
; free var typing
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(29,4-29,7); use=FStar.Set.fsti(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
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
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.PCM.Fraction.fractional @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.fractional))
  :named typing_Pulse.Lib.PCM.Fraction.fractional))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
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
; universe local constant
(declare-fun uu___157 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; i: nat -> P.fractional elt
(declare-fun Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 (Universe Term) Term)
; kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
  :named kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u2 @x3)))
    :qid Pulse.Lib.PCM.Array_pre_typing_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
  :named Pulse.Lib.PCM.Array_pre_typing_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
; interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.nat)
         (HasType (ApplyTT @x0 @x3) (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u1 @x2)))
    :qid Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
  :named Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))

(declare-fun Tm_abs_31b34cf7c732061013ae4bf31f49b94f (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(35,4-37,43); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1))
    :pattern ((Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
  :named typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
; interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(35,4-37,43); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (let
       ((@lb7
         (Prims.op_BarBar
          (Prims.op_BarBar
           (Prims.op_GreaterThan (Prims.op_Addition @x4 (FStar.Seq.Base.length @u1 @x2 @x3)) @x6)
           (Prims.op_LessThan @x0 @x4))
          (Prims.op_GreaterThanOrEqual
           @x0
           (Prims.op_Addition @x4 (FStar.Seq.Base.length @u1 @x2 @x3))))))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         @x2
         PulseCore.FractionalPermission.perm
         (FStar.Seq.Base.index @u1 @x2 @x3 (Prims.op_Subtraction @x0 @x4))
         @x5)))))
    :pattern ((ApplyTT (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
  :named interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
; Encoding query formula : forall (elt: Type)
;   (len: Prims.nat)
;   (offset: Prims.nat)
;   (s: FStar.Seq.Base.seq elt)
;   (p: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *)
;   (forall (i: Prims.nat).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post (Pulse.Lib.PCM.Fraction.fractional elt)).
;         (forall (x: Pulse.Lib.PCM.Fraction.fractional elt). {:pattern Prims.guard_free (k x)} k x) ==>
;         ~((offset + FStar.Seq.Base.length s > len || i < offset ||
;           i >= offset + FStar.Seq.Base.length s) =
;           true) ==>
;         (forall (b: Prims.bool).
;             (offset + FStar.Seq.Base.length s > len || i < offset ||
;             i >= offset + FStar.Seq.Base.length s) ==
;             b ==>
;             i - offset >= 0 /\ i - offset < FStar.Seq.Base.length s)) /\
;   (forall (any_result: (i: Prims.nat -> Pulse.Lib.PCM.Fraction.fractional elt)).
;       (fun i ->
;           (match
;               offset + FStar.Seq.Base.length s > len || i < offset ||
;               i >= offset + FStar.Seq.Base.length s
;             with
;             | true -> FStar.Pervasives.Native.None
;             | _ -> FStar.Pervasives.Native.Some (FStar.Seq.Base.index s (i - offset), p))
;           <:
;           Pulse.Lib.PCM.Fraction.fractional elt) ==
;       any_result ==>
;       Prims.hasEq (Pulse.Lib.PCM.Array.index_t len) /\
;       (forall (return_val: Prims.eqtype).
;           return_val == Pulse.Lib.PCM.Array.index_t len ==>
;           (forall (any_result:
;               FStar.Map.t (Pulse.Lib.PCM.Array.index_t len) (Pulse.Lib.PCM.Fraction.fractional elt))
;             .
;               FStar.Map.map_literal any_result == any_result ==>
;               FStar.Set.equal (FStar.Map.domain (FStar.Map.map_literal any_result))
;                 (FStar.Set.complement FStar.Set.empty))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_carrier’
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
       (HasType @x0 (Tm_type uu___157))
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 (FStar.Seq.Base.seq uu___157 @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
      (and
       ;; def=Pulse.Lib.PCM.Array.fst(34,1-39,17); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Prims.nat)
          ;; def=Pulse.Lib.PCM.Array.fst(34,1-39,17); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType
               @x6
               (Prims.pure_post uu___157 (Pulse.Lib.PCM.Fraction.fractional uu___157 @x0)))
              ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
              (forall ((@x7 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
                 (ApplyTT @x6 @x7))
                :pattern ((ApplyTT @x6 @x7))
                :qid @query.3))
              ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
              (not
               ;; def=Pulse.Lib.PCM.Array.fst(35,7-35,78); use=Pulse.Lib.PCM.Array.fst(35,7-35,78)
               (=
                (Prims.op_BarBar
                 (Prims.op_BarBar
                  (Prims.op_GreaterThan
                   (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___157 @x0 @x3))
                   @x1)
                  (Prims.op_LessThan @x5 @x2))
                 (Prims.op_GreaterThanOrEqual
                  @x5
                  (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___157 @x0 @x3))))
                (BoxBool true))))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 Prims.bool)
                 ;; def=Pulse.Lib.PCM.Array.fst(35,7-37,43); use=Pulse.Lib.PCM.Array.fst(35,7-37,43)
                 (=
                  (Prims.op_BarBar
                   (Prims.op_BarBar
                    (Prims.op_GreaterThan
                     (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___157 @x0 @x3))
                     @x1)
                    (Prims.op_LessThan @x5 @x2))
                   (Prims.op_GreaterThanOrEqual
                    @x5
                    (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___157 @x0 @x3))))
                  @x7))
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(37,27-37,39)
                (and
                 ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(37,27-37,39)
                 (or
                  label_1
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(37,27-37,39)
                  (>= (BoxInt_proj_0 (Prims.op_Subtraction @x5 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(37,27-37,39)
                 (or
                  label_2
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(37,27-37,39)
                  (<
                   (BoxInt_proj_0 (Prims.op_Subtraction @x5 @x2))
                   (BoxInt_proj_0 (FStar.Seq.Base.length uu___157 @x0 @x3))))))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 uu___157 @x0))
           ;; def=Pulse.Lib.PCM.Array.fst(34,6-37,43); use=Pulse.Lib.PCM.Array.fst(34,6-37,43)
           (= (Tm_abs_31b34cf7c732061013ae4bf31f49b94f uu___157 @x0 @x3 @x2 @x4 @x1) @x5))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
          (and
           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
           (or
            label_3
            ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
             (Prims.hasEq
              U_zero
              (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1)))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.eqtype)
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
               (= @x6 (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType
                   @x7
                   (FStar.Map.t
                    uu___157
                    (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                    (Pulse.Lib.PCM.Fraction.fractional uu___157 @x0)))
                  ;; def=Pulse.Lib.PCM.Array.fst(33,6-39,17); use=Pulse.Lib.PCM.Array.fst(34,1-39,17)
                  (=
                   (FStar.Map.map_literal
                    uu___157
                    (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                    (Pulse.Lib.PCM.Fraction.fractional uu___157 @x0)
                    @x5)
                   @x7))
                 ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Array.fst(39,2-39,17)
                 (or
                  label_4
                  ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Array.fst(39,2-39,17)
                  (Valid
                   ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Array.fst(39,2-39,17)
                   (FStar.Set.equal
                    (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                    (FStar.Map.domain
                     uu___157
                     (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                     (Pulse.Lib.PCM.Fraction.fractional uu___157 @x0)
                     (FStar.Map.map_literal
                      uu___157
                      (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                      (Pulse.Lib.PCM.Fraction.fractional uu___157 @x0)
                      @x5))
                    (FStar.Set.complement
                     (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                     (FStar.Set.empty
                      (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))))))))
                :qid @query.7)))
             :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.Array.mk_carrier, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.PCM.Array.carrier (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Array.mk_carrier (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Map.map (Universe Term Term) Term)
(declare-fun Tm_abs_31b34cf7c732061013ae4bf31f49b94f (Universe Term Term Term Term Term) Term)
; i: Prims.nat -> Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; i: nat -> P.fractional elt
(declare-fun Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b (Universe Term Term) Term)
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Seq.Properties.found; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(380,14-380,17); use=FStar.Seq.Properties.fsti(380,14-380,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.Seq.Properties.fsti(380,14-380,17); use=FStar.Seq.Properties.fsti(380,14-380,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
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
; interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,12-34,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,12-34,41)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.nat)
         (HasType (ApplyTT @x0 @x3) (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u1 @x2)))
    :qid Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
  :named Pulse.Lib.PCM.Array_interpretation_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Pulse.Lib.PCM.Array.carrier
;;; Fact-ids: Name Pulse.Lib.PCM.Array.carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(13,4-13,11); use=Pulse.Lib.PCM.Array.fst(13,4-13,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.Array.carrier @u0 @x1 @x2)
     (Pulse.Lib.PCM.Map.map
      @u0
      (Pulse.Lib.PCM.Array.index_t @x2)
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Array.carrier @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.Array.carrier))
  :named equation_Pulse.Lib.PCM.Array.carrier))
; Equation for Pulse.Lib.PCM.Array.mk_carrier
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(27,4-27,14); use=Pulse.Lib.PCM.Array.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Array.mk_carrier @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Map.map_literal
      @u0
      (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x2))
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
      (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u0 @x1 @x4 @x3 @x5 @x2)))
    :pattern ((Pulse.Lib.PCM.Array.mk_carrier @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.PCM.Array.mk_carrier))
  :named equation_Pulse.Lib.PCM.Array.mk_carrier))
; Equation for Pulse.Lib.PCM.Map.map
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(33,4-33,7); use=Pulse.Lib.PCM.Map.fst(33,4-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.Map.map @u0 @x1 @x2)
     (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.Map.map @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.Map.map))
  :named equation_Pulse.Lib.PCM.Map.map))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Map.t @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2))))
    :qid haseqTm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named haseqTm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
; interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(35,4-37,43); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (let
       ((@lb7
         (Prims.op_BarBar
          (Prims.op_BarBar
           (Prims.op_GreaterThan (Prims.op_Addition @x4 (FStar.Seq.Base.length @u1 @x2 @x3)) @x6)
           (Prims.op_LessThan @x0 @x4))
          (Prims.op_GreaterThanOrEqual
           @x0
           (Prims.op_Addition @x4 (FStar.Seq.Base.length @u1 @x2 @x3))))))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.None
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         @x2
         PulseCore.FractionalPermission.perm
         (FStar.Seq.Base.index @u1 @x2 @x3 (Prims.op_Subtraction @x0 @x4))
         @x5)))))
    :pattern ((ApplyTT (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
  :named interpretation_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Seq.Properties.found; Namespace FStar.Seq.Properties
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(34,12-34,41); use=Pulse.Lib.PCM.Array.fst(34,12-34,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
  :named kinding_Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Map.t @u2 @x3 @x4))
      ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Map.fst(35,4-35,53)
      (Valid
       ;; def=Pulse.Lib.PCM.Map.fst(35,4-35,53); use=Pulse.Lib.PCM.Map.fst(35,4-35,53)
       (FStar.Set.equal
        @x3
        (FStar.Map.domain @u2 @x3 @x4 @x1)
        (FStar.Set.complement @x3 (FStar.Set.empty @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named refinement_interpretation_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(34,2-36,3); use=Pulse.Lib.PCM.Map.fst(34,2-36,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
  :named refinement_kinding_Tm_refine_ec1fb8af3c9ccf0fcda5829ffd77742b))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Array.carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(13,4-13,11); use=Pulse.Lib.PCM.Array.fst(13,4-13,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat)))
     (HasType (Pulse.Lib.PCM.Array.carrier @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Array.carrier @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.Array.carrier))
  :named typing_Pulse.Lib.PCM.Array.carrier))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(27,4-27,14); use=Pulse.Lib.PCM.Array.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 Prims.nat)
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x5 PulseCore.FractionalPermission.perm))
     (HasType
      (Pulse.Lib.PCM.Array.mk_carrier @u0 @x1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.PCM.Array.carrier @u0 @x1 (FStar.Ghost.hide U_zero Prims.nat @x2))))
    :pattern ((Pulse.Lib.PCM.Array.mk_carrier @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.PCM.Array.mk_carrier))
  :named typing_Pulse.Lib.PCM.Array.mk_carrier))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Map.map; Namespace Pulse.Lib.PCM.Map
(assert
 (! ;; def=Pulse.Lib.PCM.Map.fst(33,4-33,7); use=Pulse.Lib.PCM.Map.fst(33,4-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 (Tm_type @u0)))
     (HasType (Pulse.Lib.PCM.Map.map @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Map.map @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.Map.map))
  :named typing_Pulse.Lib.PCM.Map.map))
; typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f
;;; Fact-ids: Name Pulse.Lib.PCM.Array.mk_carrier; Namespace Pulse.Lib.PCM.Array
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(35,4-37,43); use=Pulse.Lib.PCM.Array.fst(35,4-37,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_b0af349eaeadda8d7e208ce87c6c4f06 @u0 @x1))
    :pattern ((Tm_abs_31b34cf7c732061013ae4bf31f49b94f @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
  :named typing_Tm_abs_31b34cf7c732061013ae4bf31f49b94f))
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
(declare-fun uu___355 () Universe)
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



(declare-fun Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,9-60,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u0 @x1 @x2 @x3 @x4 @x5)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b))
  :named typing_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b))
; interpretation_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,9-60,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Seq.Base.length @u1 @x2 @x3)))
      (Prims.eq2
       @u1
       (FStar.Pervasives.Native.option
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm))
       (FStar.Map.sel
        @u1
        (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x4))
        (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)
        (Pulse.Lib.PCM.Array.mk_carrier @u1 @x2 @x4 @x5 @x3 @x6)
        (Prims.op_Addition @x5 @x0))
       (FStar.Pervasives.Native.Some
        @u1
        (FStar.Pervasives.Native.tuple2 @u1 U_zero @x2 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2
         @u1
         U_zero
         @x2
         PulseCore.FractionalPermission.perm
         (FStar.Seq.Base.index @u1 @x2 @x3 @x0)
         @x6)))))
    :pattern ((ApplyTT (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b))
  :named interpretation_Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,9-60,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       Prims.nat
       (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u0 @x1 @x2 @x3 @x4 @x5)))
     ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,9-60,83)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 Prims.nat)
         ;; def=Pulse.Lib.PCM.Array.fst(59,28-59,45); use=Pulse.Lib.PCM.Array.fst(59,28-59,45)
         (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x2))))
        ;; def=Pulse.Lib.PCM.Array.fst(60,5-60,82); use=Pulse.Lib.PCM.Array.fst(60,5-60,82)
        (=
         (FStar.Map.sel
          @u0
          (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x3))
          (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
          (Pulse.Lib.PCM.Array.mk_carrier @u0 @x1 @x3 @x4 @x2 @x5)
          (Prims.op_Addition @x4 @x6))
         (FStar.Pervasives.Native.Some
          @u0
          (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           U_zero
           @x1
           PulseCore.FractionalPermission.perm
           (FStar.Seq.Base.index @u0 @x1 @x2 @x6)
           @x5))))
       :qid l_quant_interp_7585a01ef0bff76e6d640fb4a22e2c71.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        Prims.nat
        (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_7585a01ef0bff76e6d640fb4a22e2c71))
  :named l_quant_interp_7585a01ef0bff76e6d640fb4a22e2c71))







; Encoding query formula : forall (elt: Type)
;   (len: Prims.nat)
;   (offset: Prims.nat)
;   (s1: FStar.Seq.Base.seq elt)
;   (s2: FStar.Seq.Base.seq elt)
;   (p1: PulseCore.FractionalPermission.perm)
;   (p2: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1 ==
;     Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2 /\ offset + FStar.Seq.Base.length s1 <= len /\
;     offset + FStar.Seq.Base.length s2 <= len /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.equal s1 s2 /\ (FStar.Seq.Base.length s1 > 0 ==> p1 == p2) ==> p pure_result) ==>
;     (forall (i: Prims.nat).
;         i < FStar.Seq.Base.length s1 ==>
;         Prims.hasEq (Pulse.Lib.PCM.Array.index_t len) /\
;         (forall (return_val: Prims.eqtype).
;             return_val == Pulse.Lib.PCM.Array.index_t len ==>
;             offset + i >= 0 /\ offset + i < len /\
;             (forall (return_val: Pulse.Lib.PCM.Array.index_t len).
;                 return_val == offset + i ==>
;                 (forall (any_result: Pulse.Lib.PCM.Fraction.fractional elt).
;                     FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1) (offset + i) ==
;                     any_result ==>
;                     i < FStar.Seq.Base.length s1)))) /\
;     (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;         (fun i ->
;             i < FStar.Seq.Base.length s1 ==>
;             FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1) (offset + i) ==
;             FStar.Pervasives.Native.Some (FStar.Seq.Base.index s1 i, p1)) ==
;         any_result ==>
;         (forall (any_result: Prims.prop).
;             (forall (i: Prims.nat).
;                 i < FStar.Seq.Base.length s1 ==>
;                 FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1) (offset + i) ==
;                 FStar.Pervasives.Native.Some (FStar.Seq.Base.index s1 i, p1)) ==
;             any_result ==>
;             (forall (i: Prims.nat).
;                 i < FStar.Seq.Base.length s1 ==>
;                 FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1) (offset + i) ==
;                 FStar.Pervasives.Native.Some (FStar.Seq.Base.index s1 i, p1)) /\
;             (forall (pure_result: Prims.unit).
;                 (forall (i: Prims.nat).
;                     i < FStar.Seq.Base.length s1 ==>
;                     FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s1 p1) (offset + i) ==
;                     FStar.Pervasives.Native.Some (FStar.Seq.Base.index s1 i, p1)) ==>
;                 (forall (i: Prims.nat).
;                     i < FStar.Seq.Base.length s2 ==>
;                     Prims.hasEq (Pulse.Lib.PCM.Array.index_t len) /\
;                     (forall (return_val: Prims.eqtype).
;                         return_val == Pulse.Lib.PCM.Array.index_t len ==>
;                         offset + i >= 0 /\ offset + i < len /\
;                         (forall (return_val: Pulse.Lib.PCM.Array.index_t len).
;                             return_val == offset + i ==>
;                             (forall (any_result: Pulse.Lib.PCM.Fraction.fractional elt).
;                                 FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2)
;                                   (offset + i) ==
;                                 any_result ==>
;                                 i < FStar.Seq.Base.length s2)))) /\
;                 (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;                     (fun i ->
;                         i < FStar.Seq.Base.length s2 ==>
;                         FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2) (offset + i) ==
;                         FStar.Pervasives.Native.Some (FStar.Seq.Base.index s2 i, p2)) ==
;                     any_result ==>
;                     (forall (any_result: Prims.prop).
;                         (forall (i: Prims.nat).
;                             i < FStar.Seq.Base.length s2 ==>
;                             FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2)
;                               (offset + i) ==
;                             FStar.Pervasives.Native.Some (FStar.Seq.Base.index s2 i, p2)) ==
;                         any_result ==>
;                         (forall (i: Prims.nat).
;                             i < FStar.Seq.Base.length s2 ==>
;                             FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2)
;                               (offset + i) ==
;                             FStar.Pervasives.Native.Some (FStar.Seq.Base.index s2 i, p2)) /\
;                         (forall (pure_result: Prims.unit).
;                             (forall (i: Prims.nat).
;                                 i < FStar.Seq.Base.length s2 ==>
;                                 FStar.Map.sel (Pulse.Lib.PCM.Array.mk_carrier len offset s2 p2)
;                                   (offset + i) ==
;                                 FStar.Pervasives.Native.Some (FStar.Seq.Base.index s2 i, p2)) ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_carrier_inj’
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
       (HasType @x0 (Tm_type uu___355))
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 (FStar.Seq.Base.seq uu___355 @x0))
       (HasType @x4 (FStar.Seq.Base.seq uu___355 @x0))
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.PCM.Array.fst(49,4-49,62); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (=
           (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x3 @x5)
           (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x4 @x6))
          ;; def=Pulse.Lib.PCM.Array.fst(50,4-50,33); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (<=
           (BoxInt_proj_0 (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___355 @x0 @x3)))
           (BoxInt_proj_0 @x1))
          ;; def=Pulse.Lib.PCM.Array.fst(51,4-51,33); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (<=
           (BoxInt_proj_0 (Prims.op_Addition @x2 (FStar.Seq.Base.length uu___355 @x0 @x4)))
           (BoxInt_proj_0 @x1))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=Pulse.Lib.PCM.Array.fst(54,4-54,21); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.Array.fst(54,4-54,21); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
               (Valid
                ;; def=Pulse.Lib.PCM.Array.fst(54,4-54,21); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                (FStar.Seq.Base.equal uu___355 @x0 @x3 @x4)))
              (implies
               ;; def=Pulse.Lib.PCM.Array.fst(55,5-55,22); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
               (>
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x3))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Pulse.Lib.PCM.Array.fst(55,27-55,35); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
               (or
                label_3
                ;; def=Pulse.Lib.PCM.Array.fst(55,27-55,35); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                (= @x5 @x6))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
         (and
          ;; def=Pulse.Lib.PCM.Array.fst(57,2-60,83); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Prims.nat)
              ;; def=Pulse.Lib.PCM.Array.fst(57,28-57,45); use=Pulse.Lib.PCM.Array.fst(57,28-57,45)
              (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x3))))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
             (and
              ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                (Prims.hasEq
                 U_zero
                 (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1)))))
              ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                  (= @x9 (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(58,41-58,53)
                  (or
                   label_5
                   ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(58,41-58,53)
                   (>= (BoxInt_proj_0 (Prims.op_Addition @x2 @x8)) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Pulse.Lib.PCM.Array.fst(11,11-11,18); use=Pulse.Lib.PCM.Array.fst(58,41-58,53)
                  (or
                   label_6
                   ;; def=Pulse.Lib.PCM.Array.fst(11,11-11,18); use=Pulse.Lib.PCM.Array.fst(58,41-58,53)
                   (< (BoxInt_proj_0 (Prims.op_Addition @x2 @x8)) (BoxInt_proj_0 @x1)))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType
                       @x10
                       (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1)))
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                      (= @x10 (Prims.op_Addition @x2 @x8)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0))
                         ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.PCM.Array.fst(57,28-58,83)
                         (=
                          (FStar.Map.sel
                           uu___355
                           (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                           (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                           (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x3 @x5)
                           (Prims.op_Addition @x2 @x8))
                          @x11))
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(58,76-58,77)
                        (or
                         label_7
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(58,76-58,77)
                         (<
                          (BoxInt_proj_0 @x8)
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x3)))))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
              ;; def=Prims.fst(264,55-264,56); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
              (= (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b uu___355 @x0 @x3 @x1 @x2 @x5) @x8))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 Prims.prop)
                 ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                 (=
                  (Prims.l_Forall
                   U_zero
                   Prims.nat
                   (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b uu___355 @x0 @x3 @x1 @x2 @x5))
                  @x9))
                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                (and
                 ;; def=Pulse.Lib.PCM.Array.fst(57,9-58,84); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 Prims.nat)
                     ;; def=Pulse.Lib.PCM.Array.fst(57,28-57,45); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                     (<
                      (BoxInt_proj_0 @x10)
                      (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x3))))
                    ;; def=Pulse.Lib.PCM.Array.fst(58,4-58,83); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                    (or
                     label_8
                     ;; def=Pulse.Lib.PCM.Array.fst(58,4-58,83); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                     (=
                      (FStar.Map.sel
                       uu___355
                       (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                       (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                       (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x3 @x5)
                       (Prims.op_Addition @x2 @x10))
                      (FStar.Pervasives.Native.Some
                       uu___355
                       (FStar.Pervasives.Native.tuple2
                        uu___355
                        U_zero
                        @x0
                        PulseCore.FractionalPermission.perm)
                       (FStar.Pervasives.Native.Mktuple2
                        uu___355
                        U_zero
                        @x0
                        PulseCore.FractionalPermission.perm
                        (FStar.Seq.Base.index uu___355 @x0 @x3 @x10)
                        @x5)))))
                   :qid @query.9))
                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 Prims.unit)
                     ;; def=Pulse.Lib.PCM.Array.fst(57,9-58,84); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Prims.nat)
                         ;; def=Pulse.Lib.PCM.Array.fst(57,28-57,45); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                         (<
                          (BoxInt_proj_0 @x11)
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x3))))
                        ;; def=Pulse.Lib.PCM.Array.fst(58,4-58,83); use=Pulse.Lib.PCM.Array.fst(57,2-57,8)
                        (=
                         (FStar.Map.sel
                          uu___355
                          (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))
                          (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                          (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x3 @x5)
                          (Prims.op_Addition @x2 @x11))
                         (FStar.Pervasives.Native.Some
                          uu___355
                          (FStar.Pervasives.Native.tuple2
                           uu___355
                           U_zero
                           @x0
                           PulseCore.FractionalPermission.perm)
                          (FStar.Pervasives.Native.Mktuple2
                           uu___355
                           U_zero
                           @x0
                           PulseCore.FractionalPermission.perm
                           (FStar.Seq.Base.index uu___355 @x0 @x3 @x11)
                           @x5))))
                       :qid @query.11)))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                    (and
                     ;; def=Pulse.Lib.PCM.Array.fst(57,2-60,83); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Prims.nat)
                         ;; def=Pulse.Lib.PCM.Array.fst(59,28-59,45); use=Pulse.Lib.PCM.Array.fst(59,28-59,45)
                         (<
                          (BoxInt_proj_0 @x11)
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x4))))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                        (and
                         ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(15,9-15,22)
                         (or
                          label_9
                          ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                          (Valid
                           ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                           (Prims.hasEq
                            U_zero
                            (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1)))))
                         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                             (=
                              @x12
                              (Pulse.Lib.PCM.Array.index_t (FStar.Ghost.hide U_zero Prims.nat @x1))))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(60,41-60,53)
                             (or
                              label_10
                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.Array.fst(60,41-60,53)
                              (>=
                               (BoxInt_proj_0 (Prims.op_Addition @x2 @x11))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=Pulse.Lib.PCM.Array.fst(11,11-11,18); use=Pulse.Lib.PCM.Array.fst(60,41-60,53)
                             (or
                              label_11
                              ;; def=Pulse.Lib.PCM.Array.fst(11,11-11,18); use=Pulse.Lib.PCM.Array.fst(60,41-60,53)
                              (< (BoxInt_proj_0 (Prims.op_Addition @x2 @x11)) (BoxInt_proj_0 @x1)))
                             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x13
                                  (Pulse.Lib.PCM.Array.index_t
                                   (FStar.Ghost.hide U_zero Prims.nat @x1)))
                                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                                 (= @x13 (Prims.op_Addition @x2 @x11)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0))
                                    ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.PCM.Array.fst(59,28-60,82)
                                    (=
                                     (FStar.Map.sel
                                      uu___355
                                      (Pulse.Lib.PCM.Array.index_t
                                       (FStar.Ghost.hide U_zero Prims.nat @x1))
                                      (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                                      (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x4 @x6)
                                      (Prims.op_Addition @x2 @x11))
                                     @x14))
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(60,76-60,77)
                                   (or
                                    label_12
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.PCM.Array.fst(60,76-60,77)
                                    (<
                                     (BoxInt_proj_0 @x11)
                                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x4)))))
                                  :qid @query.15)))
                               :qid @query.14))))
                           :qid @query.13))))
                       :qid @query.12))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                         ;; def=Prims.fst(264,55-264,56); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                         (=
                          (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b uu___355 @x0 @x4 @x1 @x2 @x6)
                          @x11))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                        (forall ((@x12 Term))
                         (! (implies
                           (and
                            (HasType @x12 Prims.prop)
                            ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.PCM.Array.fst(57,2-60,83)
                            (=
                             (Prims.l_Forall
                              U_zero
                              Prims.nat
                              (Tm_abs_7bf3862daac0d982fcddc71f3ed00c7b uu___355 @x0 @x4 @x1 @x2 @x6))
                             @x12))
                           ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                           (and
                            ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.nat)
                                ;; def=Pulse.Lib.PCM.Array.fst(59,28-59,45); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                (<
                                 (BoxInt_proj_0 @x13)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x4))))
                               ;; def=Pulse.Lib.PCM.Array.fst(60,5-60,82); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                               (or
                                label_13
                                ;; def=Pulse.Lib.PCM.Array.fst(60,5-60,82); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                (=
                                 (FStar.Map.sel
                                  uu___355
                                  (Pulse.Lib.PCM.Array.index_t
                                   (FStar.Ghost.hide U_zero Prims.nat @x1))
                                  (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                                  (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x4 @x6)
                                  (Prims.op_Addition @x2 @x13))
                                 (FStar.Pervasives.Native.Some
                                  uu___355
                                  (FStar.Pervasives.Native.tuple2
                                   uu___355
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm)
                                  (FStar.Pervasives.Native.Mktuple2
                                   uu___355
                                   U_zero
                                   @x0
                                   PulseCore.FractionalPermission.perm
                                   (FStar.Seq.Base.index uu___355 @x0 @x4 @x13)
                                   @x6)))))
                              :qid @query.18))
                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 Prims.unit)
                                ;; def=Pulse.Lib.PCM.Array.fst(59,9-60,83); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType @x14 Prims.nat)
                                    ;; def=Pulse.Lib.PCM.Array.fst(59,28-59,45); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                    (<
                                     (BoxInt_proj_0 @x14)
                                     (BoxInt_proj_0 (FStar.Seq.Base.length uu___355 @x0 @x4))))
                                   ;; def=Pulse.Lib.PCM.Array.fst(60,5-60,82); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                   (=
                                    (FStar.Map.sel
                                     uu___355
                                     (Pulse.Lib.PCM.Array.index_t
                                      (FStar.Ghost.hide U_zero Prims.nat @x1))
                                     (Pulse.Lib.PCM.Fraction.fractional uu___355 @x0)
                                     (Pulse.Lib.PCM.Array.mk_carrier uu___355 @x0 @x1 @x2 @x4 @x6)
                                     (Prims.op_Addition @x2 @x14))
                                    (FStar.Pervasives.Native.Some
                                     uu___355
                                     (FStar.Pervasives.Native.tuple2
                                      uu___355
                                      U_zero
                                      @x0
                                      PulseCore.FractionalPermission.perm)
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___355
                                      U_zero
                                      @x0
                                      PulseCore.FractionalPermission.perm
                                      (FStar.Seq.Base.index uu___355 @x0 @x4 @x14)
                                      @x6))))
                                  :qid @query.20)))
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Array.fst(59,2-59,8)
                                (ApplyTT @x7 @x13)))
                              :qid @query.19))))
                          :qid @query.17)))
                       :qid @query.16))))
                   :qid @query.10))))
               :qid @query.8)))
            :qid @query.7))))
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

; QUERY ID: (Pulse.Lib.PCM.Array.mk_carrier_inj, 1)
; STATUS: unsat
