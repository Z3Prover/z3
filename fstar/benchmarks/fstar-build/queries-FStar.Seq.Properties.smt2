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

(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
; universe local constant
(declare-fun uu___121 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c72701b479664652d51610b979b8596b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fsti(27,71-27,141)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c72701b479664652d51610b979b8596b))
  :named refinement_kinding_Tm_refine_c72701b479664652d51610b979b8596b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fsti(27,71-27,141)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c72701b479664652d51610b979b8596b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(27,80-27,101); use=FStar.Seq.Properties.fsti(27,80-27,101)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=FStar.Seq.Properties.fsti(27,105-27,140); use=FStar.Seq.Properties.fsti(27,105-27,140)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(27,105-27,140); use=FStar.Seq.Properties.fsti(27,105-27,140)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c72701b479664652d51610b979b8596b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c72701b479664652d51610b979b8596b))
  :named refinement_interpretation_Tm_refine_c72701b479664652d51610b979b8596b))
; haseq for Tm_refine_c72701b479664652d51610b979b8596b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fsti(27,71-27,141)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c72701b479664652d51610b979b8596b))
  :named haseqTm_refine_c72701b479664652d51610b979b8596b))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(28,5-28,37); use=FStar.Seq.Properties.fsti(28,5-28,10)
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
; Encoding query formula : (forall (a: Type) (s1: FStar.Seq.Base.seq a) (s2: FStar.Seq.Base.seq a) (t1: FStar.Seq.Base.seq a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (t2: FStar.Seq.Base.seq a).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq Prims.nat) /\
; (forall (a: Type)
;     (s1: FStar.Seq.Base.seq a)
;     (s2: FStar.Seq.Base.seq a)
;     (t1: FStar.Seq.Base.seq a)
;     (t2:
;     FStar.Seq.Base.seq a
;       { FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 /\
;         FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) })
;     (i: Prims.nat{i < FStar.Seq.Base.length s1})
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     i < FStar.Seq.Base.length s1 ==> i < FStar.Seq.Base.length t1)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Properties.lemma_append_inj_l’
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
   ;; def=FStar.Seq.Properties.fsti(27,0-28,37); use=FStar.Seq.Properties.fsti(27,0-28,37)
   (and
    ;; def=FStar.Seq.Properties.fsti(27,0-28,37); use=FStar.Seq.Properties.fsti(27,0-28,37)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___121))
        (HasType @x1 (FStar.Seq.Base.seq uu___121 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___121 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___121 @x0)))
       ;; def=FStar.Seq.Properties.fsti(27,27-28,37); use=FStar.Seq.Properties.fsti(27,27-28,37)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.Seq.Base.seq uu___121 @x0))
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(27,80-27,86)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(27,80-27,86)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(27,80-27,86)
            (Prims.hasEq U_zero Prims.nat))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.Seq.Properties.fsti(27,0-28,37); use=FStar.Seq.Properties.fsti(27,0-28,37)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___121))
        (HasType @x1 (FStar.Seq.Base.seq uu___121 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___121 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___121 @x0))
        (HasType @x4 (Tm_refine_c72701b479664652d51610b979b8596b uu___121 @x0 @x1 @x3 @x2))
        (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___121 @x0 @x1))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=FStar.Seq.Properties.fsti(27,151-27,164); use=FStar.Seq.Properties.fsti(28,35-28,36)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x1))))
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fsti(28,35-28,36)
       (or
        label_2
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fsti(28,35-28,36)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x3)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; universe local constant
(declare-fun uu___121 () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c72701b479664652d51610b979b8596b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fst(22,4-22,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c72701b479664652d51610b979b8596b))
  :named refinement_kinding_Tm_refine_c72701b479664652d51610b979b8596b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fst(22,4-22,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c72701b479664652d51610b979b8596b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(27,80-27,101); use=FStar.Seq.Properties.fst(22,4-22,22)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=FStar.Seq.Properties.fsti(27,105-27,140); use=FStar.Seq.Properties.fst(22,4-22,22)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(27,105-27,140); use=FStar.Seq.Properties.fst(22,4-22,22)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c72701b479664652d51610b979b8596b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c72701b479664652d51610b979b8596b))
  :named refinement_interpretation_Tm_refine_c72701b479664652d51610b979b8596b))
; haseq for Tm_refine_c72701b479664652d51610b979b8596b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(27,71-27,141); use=FStar.Seq.Properties.fst(22,4-22,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c72701b479664652d51610b979b8596b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c72701b479664652d51610b979b8596b))
  :named haseqTm_refine_c72701b479664652d51610b979b8596b))




; Encoding query formula : forall (_: Type)
;   (s1: FStar.Seq.Base.seq _)
;   (s2: FStar.Seq.Base.seq _)
;   (t1: FStar.Seq.Base.seq _)
;   (t2:
;   FStar.Seq.Base.seq _
;     { FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 /\
;       FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) })
;   (i: Prims.nat{i < FStar.Seq.Base.length s1}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.index s1 i == FStar.Seq.Base.index t1 i ==> p pure_result) ==>
;     (i < FStar.Seq.Base.length s1 ==> i < FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2)) /\
;     (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s1}).
;         i == any_result ==>
;         (forall (any_result: _).
;             FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) i == any_result ==>
;             (forall (any_result: Prims.prop).
;                 FStar.Seq.Base.index s1 i == FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) i ==
;                 any_result ==>
;                 FStar.Seq.Base.index s1 i == FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) i /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.Seq.Base.index s1 i ==
;                     FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) i ==>
;                     (i < FStar.Seq.Base.length s1 ==> i < FStar.Seq.Base.length t1) /\
;                     (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s1}).
;                         i == any_result ==>
;                         (forall (any_result: _).
;                             FStar.Seq.Base.index t1 i == any_result ==>
;                             (i < FStar.Seq.Base.length s1 ==>
;                               i < FStar.Seq.Base.length (FStar.Seq.Base.append t1 t2)) /\
;                             (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s1}).
;                                 i == any_result ==>
;                                 (forall (any_result: _).
;                                     FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2) i ==
;                                     any_result ==>
;                                     (forall (any_result: Prims.prop).
;                                         FStar.Seq.Base.index t1 i ==
;                                         FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2) i ==
;                                         any_result ==>
;                                         FStar.Seq.Base.index t1 i ==
;                                         FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2) i /\
;                                         (forall (pure_result: Prims.unit).
;                                             FStar.Seq.Base.index t1 i ==
;                                             FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2) i ==>
;                                             p pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_append_inj_l’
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
       (HasType @x0 (Tm_type uu___121))
       (HasType @x1 (FStar.Seq.Base.seq uu___121 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___121 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___121 @x0))
       (HasType @x4 (Tm_refine_c72701b479664652d51610b979b8596b uu___121 @x0 @x1 @x3 @x2))
       (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___121 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(23,2-24,49)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Seq.Properties.fsti(28,11-28,37); use=FStar.Seq.Properties.fst(23,2-24,49)
              (or
               label_2
               ;; def=FStar.Seq.Properties.fsti(28,11-28,37); use=FStar.Seq.Properties.fst(23,2-24,49)
               (=
                (FStar.Seq.Base.index uu___121 @x0 @x1 @x5)
                (FStar.Seq.Base.index uu___121 @x0 @x3 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(23,2-24,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(23,2-24,49)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(23,2-24,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(23,2-24,49)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(23,2-24,49)
         (and
          (implies
           ;; def=FStar.Seq.Properties.fsti(27,151-27,164); use=FStar.Seq.Properties.fst(23,46-23,47)
           (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x1)))
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(23,46-23,47)
           (or
            label_3
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(23,46-23,47)
            (<
             (BoxInt_proj_0 @x5)
             (BoxInt_proj_0
              (FStar.Seq.Base.length uu___121 @x0 (FStar.Seq.Base.append uu___121 @x0 @x1 @x2))))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___121 @x0 @x1))
              ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Properties.fst(23,2-24,49)
              (= @x5 @x7))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 ;; def=Prims.fst(160,48-160,49); use=FStar.Seq.Properties.fst(23,2-24,49)
                 (=
                  (FStar.Seq.Base.index
                   uu___121
                   @x0
                   (FStar.Seq.Base.append uu___121 @x0 @x1 @x2)
                   @x5)
                  @x8))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.prop)
                    ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Properties.fst(23,2-24,49)
                    (=
                     (Prims.eq2
                      uu___121
                      @x0
                      (FStar.Seq.Base.index uu___121 @x0 @x1 @x5)
                      (FStar.Seq.Base.index
                       uu___121
                       @x0
                       (FStar.Seq.Base.append uu___121 @x0 @x1 @x2)
                       @x5))
                     @x9))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(23,2-23,8)
                   (and
                    ;; def=FStar.Seq.Properties.fst(23,9-23,49); use=FStar.Seq.Properties.fst(23,2-23,8)
                    (or
                     label_4
                     ;; def=FStar.Seq.Properties.fst(23,9-23,49); use=FStar.Seq.Properties.fst(23,2-23,8)
                     (=
                      (FStar.Seq.Base.index uu___121 @x0 @x1 @x5)
                      (FStar.Seq.Base.index
                       uu___121
                       @x0
                       (FStar.Seq.Base.append uu___121 @x0 @x1 @x2)
                       @x5)))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(23,2-23,8)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.unit)
                        ;; def=FStar.Seq.Properties.fst(23,9-23,49); use=FStar.Seq.Properties.fst(23,2-23,8)
                        (=
                         (FStar.Seq.Base.index uu___121 @x0 @x1 @x5)
                         (FStar.Seq.Base.index
                          uu___121
                          @x0
                          (FStar.Seq.Base.append uu___121 @x0 @x1 @x2)
                          @x5)))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(23,2-24,49)
                       (and
                        (implies
                         ;; def=FStar.Seq.Properties.fsti(27,151-27,164); use=FStar.Seq.Properties.fst(24,19-24,20)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x1)))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(24,19-24,20)
                         (or
                          label_5
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(24,19-24,20)
                          (<
                           (BoxInt_proj_0 @x5)
                           (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x3)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType
                             @x11
                             (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___121 @x0 @x1))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Properties.fst(23,2-24,49)
                            (= @x5 @x11))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 @x0)
                               ;; def=Prims.fst(160,41-160,42); use=FStar.Seq.Properties.fst(23,2-24,49)
                               (= (FStar.Seq.Base.index uu___121 @x0 @x3 @x5) @x12))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(23,2-24,49)
                              (and
                               (implies
                                ;; def=FStar.Seq.Properties.fsti(27,151-27,164); use=FStar.Seq.Properties.fst(24,46-24,47)
                                (<
                                 (BoxInt_proj_0 @x5)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___121 @x0 @x1)))
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(24,46-24,47)
                                (or
                                 label_6
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(24,46-24,47)
                                 (<
                                  (BoxInt_proj_0 @x5)
                                  (BoxInt_proj_0
                                   (FStar.Seq.Base.length
                                    uu___121
                                    @x0
                                    (FStar.Seq.Base.append uu___121 @x0 @x3 @x4))))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___121 @x0 @x1))
                                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Properties.fst(23,2-24,49)
                                   (= @x5 @x13))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType @x14 @x0)
                                      ;; def=Prims.fst(160,48-160,49); use=FStar.Seq.Properties.fst(23,2-24,49)
                                      (=
                                       (FStar.Seq.Base.index
                                        uu___121
                                        @x0
                                        (FStar.Seq.Base.append uu___121 @x0 @x3 @x4)
                                        @x5)
                                       @x14))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(23,2-24,49)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.prop)
                                         ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Properties.fst(23,2-24,49)
                                         (=
                                          (Prims.eq2
                                           uu___121
                                           @x0
                                           (FStar.Seq.Base.index uu___121 @x0 @x3 @x5)
                                           (FStar.Seq.Base.index
                                            uu___121
                                            @x0
                                            (FStar.Seq.Base.append uu___121 @x0 @x3 @x4)
                                            @x5))
                                          @x15))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(24,2-24,8)
                                        (and
                                         ;; def=FStar.Seq.Properties.fst(24,9-24,49); use=FStar.Seq.Properties.fst(24,2-24,8)
                                         (or
                                          label_7
                                          ;; def=FStar.Seq.Properties.fst(24,9-24,49); use=FStar.Seq.Properties.fst(24,2-24,8)
                                          (=
                                           (FStar.Seq.Base.index uu___121 @x0 @x3 @x5)
                                           (FStar.Seq.Base.index
                                            uu___121
                                            @x0
                                            (FStar.Seq.Base.append uu___121 @x0 @x3 @x4)
                                            @x5)))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(24,2-24,8)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType @x16 Prims.unit)
                                             ;; def=FStar.Seq.Properties.fst(24,9-24,49); use=FStar.Seq.Properties.fst(24,2-24,8)
                                             (=
                                              (FStar.Seq.Base.index uu___121 @x0 @x3 @x5)
                                              (FStar.Seq.Base.index
                                               uu___121
                                               @x0
                                               (FStar.Seq.Base.append uu___121 @x0 @x3 @x4)
                                               @x5)))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(24,2-24,8)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(24,2-24,8)
                                             (ApplyTT @x6 @x16)))
                                           :qid @query.12))))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6))))
                  :qid @query.5)))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_l, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___121 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (s1: FStar.Seq.Base.seq _) (s2: FStar.Seq.Base.seq _) (t1: FStar.Seq.Base.seq _).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t2: FStar.Seq.Base.seq _).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq Prims.nat
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lemma_append_inj_l’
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
       (HasType @x0 (Tm_type uu___121))
       (HasType @x1 (FStar.Seq.Base.seq uu___121 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___121 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___121 @x0)))
      ;; def=FStar.Seq.Properties.fst(23,2-24,49); use=FStar.Seq.Properties.fst(23,2-24,49)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Seq.Base.seq uu___121 @x0))
         ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(22,4-22,22)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(23,2-24,49)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(23,2-24,49)
           (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_l, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___143 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_39a96f23c28007ccd409f30351c09e0f (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fsti(30,71-30,166)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named refinement_kinding_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fsti(30,71-30,166)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(30,80-30,101); use=FStar.Seq.Properties.fsti(30,80-30,101)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=FStar.Seq.Properties.fsti(30,105-30,126); use=FStar.Seq.Properties.fsti(30,105-30,126)
      (= (FStar.Seq.Base.length @u2 @x3 @x6) (FStar.Seq.Base.length @u2 @x3 @x1))
      ;; def=FStar.Seq.Properties.fsti(30,130-30,165); use=FStar.Seq.Properties.fsti(30,130-30,165)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(30,130-30,165); use=FStar.Seq.Properties.fsti(30,130-30,165)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named refinement_interpretation_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
; haseq for Tm_refine_39a96f23c28007ccd409f30351c09e0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fsti(30,71-30,166)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named haseqTm_refine_39a96f23c28007ccd409f30351c09e0f))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(31,5-31,48); use=FStar.Seq.Properties.fsti(31,5-31,10)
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
; Encoding query formula : (forall (a: Type) (s1: FStar.Seq.Base.seq a) (s2: FStar.Seq.Base.seq a) (t1: FStar.Seq.Base.seq a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (t2: FStar.Seq.Base.seq a).
;       Prims.hasEq Prims.nat /\
;       (FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 ==> Prims.hasEq Prims.nat)) /\
; (forall (a: Type)
;     (s1: FStar.Seq.Base.seq a)
;     (s2: FStar.Seq.Base.seq a)
;     (t1: FStar.Seq.Base.seq a)
;     (t2:
;     FStar.Seq.Base.seq a
;       { FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 /\
;         FStar.Seq.Base.length s2 = FStar.Seq.Base.length t2 /\
;         FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) })
;     (i: Prims.nat{i < FStar.Seq.Base.length s2})
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     i < FStar.Seq.Base.length s2 ==> i < FStar.Seq.Base.length t2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Properties.lemma_append_inj_r’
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
   ;; def=FStar.Seq.Properties.fsti(30,0-31,48); use=FStar.Seq.Properties.fsti(30,0-31,48)
   (and
    ;; def=FStar.Seq.Properties.fsti(30,0-31,48); use=FStar.Seq.Properties.fsti(30,0-31,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___143))
        (HasType @x1 (FStar.Seq.Base.seq uu___143 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___143 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___143 @x0)))
       ;; def=FStar.Seq.Properties.fsti(30,27-31,48); use=FStar.Seq.Properties.fsti(30,27-31,48)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.Seq.Base.seq uu___143 @x0))
          ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fsti(30,80-30,123)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,80-30,86)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,80-30,86)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,80-30,86)
             (Prims.hasEq U_zero Prims.nat)))
           (implies
            ;; def=FStar.Seq.Properties.fsti(30,80-30,101); use=FStar.Seq.Properties.fsti(30,80-30,101)
            (= (FStar.Seq.Base.length uu___143 @x0 @x1) (FStar.Seq.Base.length uu___143 @x0 @x3))
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,117-30,123)
            (or
             label_2
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,117-30,123)
             (Valid
              ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(30,117-30,123)
              (Prims.hasEq U_zero Prims.nat))))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.Seq.Properties.fsti(30,0-31,48); use=FStar.Seq.Properties.fsti(30,0-31,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___143))
        (HasType @x1 (FStar.Seq.Base.seq uu___143 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___143 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___143 @x0))
        (HasType @x4 (Tm_refine_39a96f23c28007ccd409f30351c09e0f uu___143 @x0 @x1 @x3 @x2))
        (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___143 @x0 @x2))
        (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=FStar.Seq.Properties.fsti(30,176-30,189); use=FStar.Seq.Properties.fsti(31,45-31,46)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___143 @x0 @x2))))
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fsti(31,45-31,46)
       (or
        label_3
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fsti(31,45-31,46)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___143 @x0 @x4)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___143 () Universe)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_39a96f23c28007ccd409f30351c09e0f (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fst(26,4-26,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named refinement_kinding_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fst(26,4-26,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(30,80-30,101); use=FStar.Seq.Properties.fst(26,4-26,22)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=FStar.Seq.Properties.fsti(30,105-30,126); use=FStar.Seq.Properties.fst(26,4-26,22)
      (= (FStar.Seq.Base.length @u2 @x3 @x6) (FStar.Seq.Base.length @u2 @x3 @x1))
      ;; def=FStar.Seq.Properties.fsti(30,130-30,165); use=FStar.Seq.Properties.fst(26,4-26,22)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(30,130-30,165); use=FStar.Seq.Properties.fst(26,4-26,22)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named refinement_interpretation_Tm_refine_39a96f23c28007ccd409f30351c09e0f))
; haseq for Tm_refine_39a96f23c28007ccd409f30351c09e0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(30,71-30,166); use=FStar.Seq.Properties.fst(26,4-26,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_39a96f23c28007ccd409f30351c09e0f @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_39a96f23c28007ccd409f30351c09e0f))
  :named haseqTm_refine_39a96f23c28007ccd409f30351c09e0f))

(declare-fun Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Properties.fst(27,25-27,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))
  :named refinement_kinding_Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Properties.fst(27,25-27,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(27,25-27,30)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 (FStar.Seq.Base.append @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))
  :named refinement_interpretation_Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))
; haseq for Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Properties.fst(27,25-27,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))
  :named haseqTm_refine_a85551fc24a5826e8f3e1dc00a8a1f22))


; Encoding query formula : forall (_: Type)
;   (s1: FStar.Seq.Base.seq _)
;   (s2: FStar.Seq.Base.seq _)
;   (t1: FStar.Seq.Base.seq _)
;   (t2:
;   FStar.Seq.Base.seq _
;     { FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 /\
;       FStar.Seq.Base.length s2 = FStar.Seq.Base.length t2 /\
;       FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) })
;   (i: Prims.nat{i < FStar.Seq.Base.length s2}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.index s2 i == FStar.Seq.Base.index t2 i ==> p pure_result) ==>
;     i + FStar.Seq.Base.length s1 >= 0 /\
;     i + FStar.Seq.Base.length s1 < FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2) /\
;     (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2)}).
;         return_val == i + FStar.Seq.Base.length s1 ==>
;         (forall (any_result: _).
;             FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) (i + FStar.Seq.Base.length s1) ==
;             any_result ==>
;             (forall (any_result: Prims.prop).
;                 FStar.Seq.Base.index s2 i ==
;                 FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) (i + FStar.Seq.Base.length s1) ==
;                 any_result ==>
;                 FStar.Seq.Base.index s2 i ==
;                 FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2) (i + FStar.Seq.Base.length s1) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.Seq.Base.index s2 i ==
;                     FStar.Seq.Base.index (FStar.Seq.Base.append s1 s2)
;                       (i + FStar.Seq.Base.length s1) ==>
;                     (i < FStar.Seq.Base.length s2 ==> i < FStar.Seq.Base.length t2) /\
;                     (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s2}).
;                         i == any_result ==>
;                         (forall (any_result: _).
;                             FStar.Seq.Base.index t2 i == any_result ==>
;                             i + FStar.Seq.Base.length t1 >= 0 /\
;                             i + FStar.Seq.Base.length t1 <
;                             FStar.Seq.Base.length (FStar.Seq.Base.append t1 t2) /\
;                             (forall (return_val:
;                                 i:
;                                 Prims.nat{i < FStar.Seq.Base.length (FStar.Seq.Base.append t1 t2)}).
;                                 return_val == i + FStar.Seq.Base.length t1 ==>
;                                 (forall (any_result: _).
;                                     FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2)
;                                       (i + FStar.Seq.Base.length t1) ==
;                                     any_result ==>
;                                     (forall (any_result: Prims.prop).
;                                         FStar.Seq.Base.index t2 i ==
;                                         FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2)
;                                           (i + FStar.Seq.Base.length t1) ==
;                                         any_result ==>
;                                         FStar.Seq.Base.index t2 i ==
;                                         FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2)
;                                           (i + FStar.Seq.Base.length t1) /\
;                                         (forall (pure_result: Prims.unit).
;                                             FStar.Seq.Base.index t2 i ==
;                                             FStar.Seq.Base.index (FStar.Seq.Base.append t1 t2)
;                                               (i + FStar.Seq.Base.length t1) ==>
;                                             p pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_append_inj_r’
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
       (HasType @x0 (Tm_type uu___143))
       (HasType @x1 (FStar.Seq.Base.seq uu___143 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___143 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___143 @x0))
       (HasType @x4 (Tm_refine_39a96f23c28007ccd409f30351c09e0f uu___143 @x0 @x1 @x3 @x2))
       (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___143 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(27,2-28,63)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Seq.Properties.fsti(31,21-31,47); use=FStar.Seq.Properties.fst(27,2-28,63)
              (or
               label_2
               ;; def=FStar.Seq.Properties.fsti(31,21-31,47); use=FStar.Seq.Properties.fst(27,2-28,63)
               (=
                (FStar.Seq.Base.index uu___143 @x0 @x2 @x5)
                (FStar.Seq.Base.index uu___143 @x0 @x4 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(27,2-28,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(27,2-28,63)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(27,2-28,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(27,2-28,63)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(27,2-28,63)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Properties.fst(27,46-27,61)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Properties.fst(27,46-27,61)
           (>=
            (BoxInt_proj_0 (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1)))
            (BoxInt_proj_0 (BoxInt 0))))
          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(27,46-27,61)
          (or
           label_4
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(27,46-27,61)
           (<
            (BoxInt_proj_0 (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1)))
            (BoxInt_proj_0
             (FStar.Seq.Base.length uu___143 @x0 (FStar.Seq.Base.append uu___143 @x0 @x1 @x2)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Properties.fst(27,2-28,63)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 uu___143 @x0 @x1 @x2))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Properties.fst(27,2-28,63)
              (= @x7 (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 @x0)
                 ;; def=Prims.fst(160,48-160,49); use=FStar.Seq.Properties.fst(27,2-28,63)
                 (=
                  (FStar.Seq.Base.index
                   uu___143
                   @x0
                   (FStar.Seq.Base.append uu___143 @x0 @x1 @x2)
                   (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1)))
                  @x8))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.prop)
                    ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Properties.fst(27,2-28,63)
                    (=
                     (Prims.eq2
                      uu___143
                      @x0
                      (FStar.Seq.Base.index uu___143 @x0 @x2 @x5)
                      (FStar.Seq.Base.index
                       uu___143
                       @x0
                       (FStar.Seq.Base.append uu___143 @x0 @x1 @x2)
                       (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1))))
                     @x9))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(27,2-27,8)
                   (and
                    ;; def=FStar.Seq.Properties.fst(27,9-27,63); use=FStar.Seq.Properties.fst(27,2-27,8)
                    (or
                     label_5
                     ;; def=FStar.Seq.Properties.fst(27,9-27,63); use=FStar.Seq.Properties.fst(27,2-27,8)
                     (=
                      (FStar.Seq.Base.index uu___143 @x0 @x2 @x5)
                      (FStar.Seq.Base.index
                       uu___143
                       @x0
                       (FStar.Seq.Base.append uu___143 @x0 @x1 @x2)
                       (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1)))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(27,2-27,8)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.unit)
                        ;; def=FStar.Seq.Properties.fst(27,9-27,63); use=FStar.Seq.Properties.fst(27,2-27,8)
                        (=
                         (FStar.Seq.Base.index uu___143 @x0 @x2 @x5)
                         (FStar.Seq.Base.index
                          uu___143
                          @x0
                          (FStar.Seq.Base.append uu___143 @x0 @x1 @x2)
                          (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x1)))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(27,2-28,63)
                       (and
                        (implies
                         ;; def=FStar.Seq.Properties.fsti(30,176-30,189); use=FStar.Seq.Properties.fst(28,19-28,20)
                         (<
                          (BoxInt_proj_0 @x5)
                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___143 @x0 @x2)))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(28,19-28,20)
                         (or
                          label_6
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(28,19-28,20)
                          (<
                           (BoxInt_proj_0 @x5)
                           (BoxInt_proj_0 (FStar.Seq.Base.length uu___143 @x0 @x4)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType
                             @x11
                             (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___143 @x0 @x2))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Properties.fst(27,2-28,63)
                            (= @x5 @x11))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 @x0)
                               ;; def=Prims.fst(160,41-160,42); use=FStar.Seq.Properties.fst(27,2-28,63)
                               (= (FStar.Seq.Base.index uu___143 @x0 @x4 @x5) @x12))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Properties.fst(27,2-28,63)
                              (and
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Properties.fst(28,46-28,61)
                               (or
                                label_7
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Properties.fst(28,46-28,61)
                                (>=
                                 (BoxInt_proj_0
                                  (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x3)))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(28,46-28,61)
                               (or
                                label_8
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Properties.fst(28,46-28,61)
                                (<
                                 (BoxInt_proj_0
                                  (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x3)))
                                 (BoxInt_proj_0
                                  (FStar.Seq.Base.length
                                   uu___143
                                   @x0
                                   (FStar.Seq.Base.append uu___143 @x0 @x3 @x4)))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Properties.fst(27,2-28,63)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Tm_refine_a85551fc24a5826e8f3e1dc00a8a1f22 uu___143 @x0 @x3 @x4))
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Properties.fst(27,2-28,63)
                                   (=
                                    @x13
                                    (Prims.op_Addition @x5 (FStar.Seq.Base.length uu___143 @x0 @x3))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType @x14 @x0)
                                      ;; def=Prims.fst(160,48-160,49); use=FStar.Seq.Properties.fst(27,2-28,63)
                                      (=
                                       (FStar.Seq.Base.index
                                        uu___143
                                        @x0
                                        (FStar.Seq.Base.append uu___143 @x0 @x3 @x4)
                                        (Prims.op_Addition
                                         @x5
                                         (FStar.Seq.Base.length uu___143 @x0 @x3)))
                                       @x14))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Properties.fst(27,2-28,63)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.prop)
                                         ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Properties.fst(27,2-28,63)
                                         (=
                                          (Prims.eq2
                                           uu___143
                                           @x0
                                           (FStar.Seq.Base.index uu___143 @x0 @x4 @x5)
                                           (FStar.Seq.Base.index
                                            uu___143
                                            @x0
                                            (FStar.Seq.Base.append uu___143 @x0 @x3 @x4)
                                            (Prims.op_Addition
                                             @x5
                                             (FStar.Seq.Base.length uu___143 @x0 @x3))))
                                          @x15))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(28,2-28,8)
                                        (and
                                         ;; def=FStar.Seq.Properties.fst(28,9-28,63); use=FStar.Seq.Properties.fst(28,2-28,8)
                                         (or
                                          label_9
                                          ;; def=FStar.Seq.Properties.fst(28,9-28,63); use=FStar.Seq.Properties.fst(28,2-28,8)
                                          (=
                                           (FStar.Seq.Base.index uu___143 @x0 @x4 @x5)
                                           (FStar.Seq.Base.index
                                            uu___143
                                            @x0
                                            (FStar.Seq.Base.append uu___143 @x0 @x3 @x4)
                                            (Prims.op_Addition
                                             @x5
                                             (FStar.Seq.Base.length uu___143 @x0 @x3)))))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(28,2-28,8)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType @x16 Prims.unit)
                                             ;; def=FStar.Seq.Properties.fst(28,9-28,63); use=FStar.Seq.Properties.fst(28,2-28,8)
                                             (=
                                              (FStar.Seq.Base.index uu___143 @x0 @x4 @x5)
                                              (FStar.Seq.Base.index
                                               uu___143
                                               @x0
                                               (FStar.Seq.Base.append uu___143 @x0 @x3 @x4)
                                               (Prims.op_Addition
                                                @x5
                                                (FStar.Seq.Base.length uu___143 @x0 @x3)))))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(28,2-28,8)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(28,2-28,8)
                                             (ApplyTT @x6 @x16)))
                                           :qid @query.12))))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6))))
                  :qid @query.5)))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_r, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___143 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (s1: FStar.Seq.Base.seq _) (s2: FStar.Seq.Base.seq _) (t1: FStar.Seq.Base.seq _).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t2: FStar.Seq.Base.seq _).
;     Prims.hasEq Prims.nat /\
;     (FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 ==> Prims.hasEq Prims.nat)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lemma_append_inj_r’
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
       (HasType @x0 (Tm_type uu___143))
       (HasType @x1 (FStar.Seq.Base.seq uu___143 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___143 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___143 @x0)))
      ;; def=FStar.Seq.Properties.fst(27,2-28,63); use=FStar.Seq.Properties.fst(27,2-28,63)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Seq.Base.seq uu___143 @x0))
         ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fst(27,2-28,63)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(26,4-26,22)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(27,2-28,63)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(27,2-28,63)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.Seq.Properties.fsti(30,80-30,101); use=FStar.Seq.Properties.fst(27,2-28,63)
           (= (FStar.Seq.Base.length uu___143 @x0 @x1) (FStar.Seq.Base.length uu___143 @x0 @x3))
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(26,4-26,22)
           (or
            label_2
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(27,2-28,63)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(27,2-28,63)
             (Prims.hasEq U_zero Prims.nat))))))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj_r, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___140 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ae1fdaf9fc85521e0121401afbfef78b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fsti(33,74-33,174)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named refinement_kinding_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fsti(33,74-33,174)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(33,84-33,132); use=FStar.Seq.Properties.fsti(33,84-33,132)
      (or
       ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fsti(33,85-33,106)
       (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
       ;; def=FStar.Seq.Properties.fsti(33,110-33,131); use=FStar.Seq.Properties.fsti(33,110-33,131)
       (= (FStar.Seq.Base.length @u2 @x3 @x6) (FStar.Seq.Base.length @u2 @x3 @x1)))
      ;; def=FStar.Seq.Properties.fsti(33,136-33,173); use=FStar.Seq.Properties.fsti(33,136-33,173)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(33,136-33,173); use=FStar.Seq.Properties.fsti(33,136-33,173)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named refinement_interpretation_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
; haseq for Tm_refine_ae1fdaf9fc85521e0121401afbfef78b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fsti(33,74-33,174)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named haseqTm_refine_ae1fdaf9fc85521e0121401afbfef78b))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(34,5-34,69); use=FStar.Seq.Properties.fsti(34,5-34,10)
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
; Encoding query formula : (forall (a: Type) (s1: FStar.Seq.Base.seq a) (s2: FStar.Seq.Base.seq a) (t1: FStar.Seq.Base.seq a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (t2: FStar.Seq.Base.seq a).
;       Prims.hasEq Prims.nat /\
;       (~(FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1) ==> Prims.hasEq Prims.nat)) /\
; (forall (a: Type)
;     (s1: FStar.Seq.Base.seq a)
;     (s2: FStar.Seq.Base.seq a)
;     (t1: FStar.Seq.Base.seq a)
;     (t2:
;     FStar.Seq.Base.seq a
;       { (FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 \/
;           FStar.Seq.Base.length s2 = FStar.Seq.Base.length t2) /\
;         FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) })
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     Prims.hasEq Prims.nat /\
;     (FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 ==> Prims.hasEq Prims.nat))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Properties.lemma_append_len_disj’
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
   ;; def=FStar.Seq.Properties.fsti(33,0-34,69); use=FStar.Seq.Properties.fsti(33,0-34,69)
   (and
    ;; def=FStar.Seq.Properties.fsti(33,0-34,69); use=FStar.Seq.Properties.fsti(33,0-34,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___140))
        (HasType @x1 (FStar.Seq.Base.seq uu___140 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___140 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___140 @x0)))
       ;; def=FStar.Seq.Properties.fsti(33,30-34,69); use=FStar.Seq.Properties.fsti(33,30-34,69)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (FStar.Seq.Base.seq uu___140 @x0))
          ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fsti(33,85-33,128)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,85-33,91)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,85-33,91)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,85-33,91)
             (Prims.hasEq U_zero Prims.nat)))
           (implies
            ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fsti(33,85-33,106)
            (not
             ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fsti(33,85-33,106)
             (= (FStar.Seq.Base.length uu___140 @x0 @x1) (FStar.Seq.Base.length uu___140 @x0 @x3)))
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,122-33,128)
            (or
             label_2
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,122-33,128)
             (Valid
              ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(33,122-33,128)
              (Prims.hasEq U_zero Prims.nat))))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.Seq.Properties.fsti(33,0-34,69); use=FStar.Seq.Properties.fsti(33,0-34,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___140))
        (HasType @x1 (FStar.Seq.Base.seq uu___140 @x0))
        (HasType @x2 (FStar.Seq.Base.seq uu___140 @x0))
        (HasType @x3 (FStar.Seq.Base.seq uu___140 @x0))
        (HasType @x4 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b uu___140 @x0 @x1 @x3 @x2))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fsti(34,21-34,64)
       (and
        ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,21-34,27)
        (or
         label_3
         ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,21-34,27)
         (Valid
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,21-34,27)
          (Prims.hasEq U_zero Prims.nat)))
        (implies
         ;; def=FStar.Seq.Properties.fsti(34,21-34,42); use=FStar.Seq.Properties.fsti(34,21-34,42)
         (= (FStar.Seq.Base.length uu___140 @x0 @x1) (FStar.Seq.Base.length uu___140 @x0 @x3))
         ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,58-34,64)
         (or
          label_4
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,58-34,64)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(34,58-34,64)
           (Prims.hasEq U_zero Prims.nat))))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Properties.lemma_append_len_disj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___140 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ae1fdaf9fc85521e0121401afbfef78b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fst(30,4-30,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named refinement_kinding_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fst(30,4-30,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(33,84-33,132); use=FStar.Seq.Properties.fst(30,4-30,25)
      (or
       ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fst(30,4-30,25)
       (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
       ;; def=FStar.Seq.Properties.fsti(33,110-33,131); use=FStar.Seq.Properties.fst(30,4-30,25)
       (= (FStar.Seq.Base.length @u2 @x3 @x6) (FStar.Seq.Base.length @u2 @x3 @x1)))
      ;; def=FStar.Seq.Properties.fsti(33,136-33,173); use=FStar.Seq.Properties.fst(30,4-30,25)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(33,136-33,173); use=FStar.Seq.Properties.fst(30,4-30,25)
       (FStar.Seq.Base.equal
        @u2
        @x3
        (FStar.Seq.Base.append @u2 @x3 @x4 @x6)
        (FStar.Seq.Base.append @u2 @x3 @x5 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named refinement_interpretation_Tm_refine_ae1fdaf9fc85521e0121401afbfef78b))
; haseq for Tm_refine_ae1fdaf9fc85521e0121401afbfef78b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(33,74-33,174); use=FStar.Seq.Properties.fst(30,4-30,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_ae1fdaf9fc85521e0121401afbfef78b))
  :named haseqTm_refine_ae1fdaf9fc85521e0121401afbfef78b))
; Encoding query formula : forall (_: Type)
;   (s1: FStar.Seq.Base.seq _)
;   (s2: FStar.Seq.Base.seq _)
;   (t1: FStar.Seq.Base.seq _)
;   (t2:
;   FStar.Seq.Base.seq _
;     { (FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 \/
;         FStar.Seq.Base.length s2 = FStar.Seq.Base.length t2) /\
;       FStar.Seq.Base.equal (FStar.Seq.Base.append s1 s2) (FStar.Seq.Base.append t1 t2) }).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1 /\
;         FStar.Seq.Base.length s2 = FStar.Seq.Base.length t2 ==>
;         p pure_result) ==>
;     FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2) ==
;     FStar.Seq.Base.length s1 + FStar.Seq.Base.length s2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.length (FStar.Seq.Base.append s1 s2) ==
;         FStar.Seq.Base.length s1 + FStar.Seq.Base.length s2 ==>
;         FStar.Seq.Base.length (FStar.Seq.Base.append t1 t2) ==
;         FStar.Seq.Base.length t1 + FStar.Seq.Base.length t2 /\
;         (forall (pure_result: Prims.unit).
;             FStar.Seq.Base.length (FStar.Seq.Base.append t1 t2) ==
;             FStar.Seq.Base.length t1 + FStar.Seq.Base.length t2 ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_append_len_disj’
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
       (HasType @x0 (Tm_type uu___140))
       (HasType @x1 (FStar.Seq.Base.seq uu___140 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___140 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___140 @x0))
       (HasType @x4 (Tm_refine_ae1fdaf9fc85521e0121401afbfef78b uu___140 @x0 @x1 @x3 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(31,2-32,54)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Seq.Properties.fsti(34,21-34,42); use=FStar.Seq.Properties.fst(31,2-32,54)
              (or
               label_2
               ;; def=FStar.Seq.Properties.fsti(34,21-34,42); use=FStar.Seq.Properties.fst(31,2-32,54)
               (= (FStar.Seq.Base.length uu___140 @x0 @x1) (FStar.Seq.Base.length uu___140 @x0 @x3)))
              ;; def=FStar.Seq.Properties.fsti(34,46-34,67); use=FStar.Seq.Properties.fst(31,2-32,54)
              (or
               label_3
               ;; def=FStar.Seq.Properties.fsti(34,46-34,67); use=FStar.Seq.Properties.fst(31,2-32,54)
               (= (FStar.Seq.Base.length uu___140 @x0 @x2) (FStar.Seq.Base.length uu___140 @x0 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(31,2-32,54)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(31,2-32,54)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(31,2-32,54)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(31,2-32,54)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(31,2-31,5)
         (and
          ;; def=FStar.Seq.Properties.fst(31,6-31,54); use=FStar.Seq.Properties.fst(31,2-31,5)
          (or
           label_4
           ;; def=FStar.Seq.Properties.fst(31,6-31,54); use=FStar.Seq.Properties.fst(31,2-31,5)
           (=
            (FStar.Seq.Base.length uu___140 @x0 (FStar.Seq.Base.append uu___140 @x0 @x1 @x2))
            (Prims.op_Addition
             (FStar.Seq.Base.length uu___140 @x0 @x1)
             (FStar.Seq.Base.length uu___140 @x0 @x2))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(31,2-31,5)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.Seq.Properties.fst(31,6-31,54); use=FStar.Seq.Properties.fst(31,2-31,5)
              (=
               (FStar.Seq.Base.length uu___140 @x0 (FStar.Seq.Base.append uu___140 @x0 @x1 @x2))
               (Prims.op_Addition
                (FStar.Seq.Base.length uu___140 @x0 @x1)
                (FStar.Seq.Base.length uu___140 @x0 @x2))))
             ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Properties.fst(32,2-32,5)
             (and
              ;; def=FStar.Seq.Properties.fst(32,6-32,54); use=FStar.Seq.Properties.fst(32,2-32,5)
              (or
               label_5
               ;; def=FStar.Seq.Properties.fst(32,6-32,54); use=FStar.Seq.Properties.fst(32,2-32,5)
               (=
                (FStar.Seq.Base.length uu___140 @x0 (FStar.Seq.Base.append uu___140 @x0 @x3 @x4))
                (Prims.op_Addition
                 (FStar.Seq.Base.length uu___140 @x0 @x3)
                 (FStar.Seq.Base.length uu___140 @x0 @x4))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Properties.fst(32,2-32,5)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 Prims.unit)
                  ;; def=FStar.Seq.Properties.fst(32,6-32,54); use=FStar.Seq.Properties.fst(32,2-32,5)
                  (=
                   (FStar.Seq.Base.length uu___140 @x0 (FStar.Seq.Base.append uu___140 @x0 @x3 @x4))
                   (Prims.op_Addition
                    (FStar.Seq.Base.length uu___140 @x0 @x3)
                    (FStar.Seq.Base.length uu___140 @x0 @x4))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(32,2-32,5)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Properties.fst(32,2-32,5)
                  (ApplyTT @x5 @x7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Properties.lemma_append_len_disj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___140 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (s1: FStar.Seq.Base.seq _) (s2: FStar.Seq.Base.seq _) (t1: FStar.Seq.Base.seq _).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t2: FStar.Seq.Base.seq _).
;     Prims.hasEq Prims.nat /\
;     (~(FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1) ==> Prims.hasEq Prims.nat)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lemma_append_len_disj’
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
       (HasType @x0 (Tm_type uu___140))
       (HasType @x1 (FStar.Seq.Base.seq uu___140 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___140 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___140 @x0)))
      ;; def=FStar.Seq.Properties.fst(31,2-32,54); use=FStar.Seq.Properties.fst(31,2-32,54)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Seq.Base.seq uu___140 @x0))
         ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fst(31,2-32,54)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(30,4-30,25)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(31,2-32,54)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(31,2-32,54)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fst(31,2-32,54)
           (not
            ;; def=FStar.Seq.Properties.fsti(33,85-33,106); use=FStar.Seq.Properties.fst(31,2-32,54)
            (= (FStar.Seq.Base.length uu___140 @x0 @x1) (FStar.Seq.Base.length uu___140 @x0 @x3)))
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(30,4-30,25)
           (or
            label_2
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(31,2-32,54)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fst(31,2-32,54)
             (Prims.hasEq U_zero Prims.nat))))))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_len_disj, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___118 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (s1: FStar.Seq.Base.seq a) (s2: FStar.Seq.Base.seq a) (t1: FStar.Seq.Base.seq a).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (t2: FStar.Seq.Base.seq a).
;     Prims.hasEq Prims.nat /\
;     (~(FStar.Seq.Base.length s1 = FStar.Seq.Base.length t1) ==> Prims.hasEq Prims.nat)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Properties.lemma_append_inj’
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
   ;; def=FStar.Seq.Properties.fsti(36,0-38,49); use=FStar.Seq.Properties.fsti(36,0-38,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___118))
       (HasType @x1 (FStar.Seq.Base.seq uu___118 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___118 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___118 @x0)))
      ;; def=FStar.Seq.Properties.fsti(36,25-38,49); use=FStar.Seq.Properties.fsti(36,25-38,49)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Seq.Base.seq uu___118 @x0))
         ;; def=FStar.Seq.Base.fsti(26,36-26,39); use=FStar.Seq.Properties.fsti(36,79-36,122)
         (and
          ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,79-36,85)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,79-36,85)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,79-36,85)
            (Prims.hasEq U_zero Prims.nat)))
          (implies
           ;; def=FStar.Seq.Properties.fsti(36,79-36,100); use=FStar.Seq.Properties.fsti(36,79-36,100)
           (not
            ;; def=FStar.Seq.Properties.fsti(36,79-36,100); use=FStar.Seq.Properties.fsti(36,79-36,100)
            (= (FStar.Seq.Base.length uu___118 @x0 @x1) (FStar.Seq.Base.length uu___118 @x0 @x3)))
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,116-36,122)
           (or
            label_2
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,116-36,122)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Properties.fsti(36,116-36,122)
             (Prims.hasEq U_zero Prims.nat))))))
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

; QUERY ID: (FStar.Seq.Properties.lemma_append_inj, 1)
; STATUS: unsat
