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

(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.Vector.Base.len_t (Dummy_sort) Term)
(declare-fun FStar.Vector.Base.raw (Universe Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; Equation for FStar.Vector.Base.len_t
;;; Fact-ids: Name FStar.Vector.Base.len_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
     (FStar.Vector.Base.len_t @u0)
     (FStar.UInt32.t Dummy_value))
    :pattern
     (;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
      (FStar.Vector.Base.len_t @u0))
    :qid equation_FStar.Vector.Base.len_t))
  :named equation_FStar.Vector.Base.len_t))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.len_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(72,4-72,9); use=FStar.Vector.Base.fsti(72,4-72,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Vector.Base.len_t @u0) Prims.eqtype)
    :pattern ((FStar.Vector.Base.len_t @u0))
    :qid typing_FStar.Vector.Base.len_t))
  :named typing_FStar.Vector.Base.len_t))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.raw; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(77,4-77,7); use=FStar.Vector.Base.fsti(77,4-77,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Vector.Base.len_t Dummy_value)))
     (HasType (FStar.Vector.Base.raw @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.Vector.Base.raw @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.raw))
  :named typing_FStar.Vector.Base.raw))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(34,4-34,21); use=FStar.Vector.Properties.fst(34,4-34,21)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
  :named refinement_kinding_Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(34,4-34,21); use=FStar.Vector.Properties.fst(34,4-34,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Properties.fst(34,13-34,19); use=FStar.Vector.Properties.fst(34,13-34,19)
      (= @x2 @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x2)))
    :qid refinement_interpretation_Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
  :named refinement_interpretation_Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
; haseq for Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(34,4-34,21); use=FStar.Vector.Properties.fst(34,4-34,21)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x0))))
    :qid haseqTm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
  :named haseqTm_refine_0251261d5a9adbe2aa6976ed4ea7693e))
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t)
;   (v: FStar.Vector.Base.raw a l)
;   (m: FStar.Vector.Base.len_t{l == m}).
;   (* - Could not prove post-condition *) l == m
; Context: While encoding a query
; While typechecking the top-level declaration ‘let coerce’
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
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.raw uu___41 @x0 @x1))
       (HasType @x3 (Tm_refine_0251261d5a9adbe2aa6976ed4ea7693e @x1)))
      ;; def=FStar.Vector.Properties.fst(32,6-34,6); use=FStar.Vector.Properties.fst(36,4-36,5)
      (or
       label_1
       ;; def=FStar.Vector.Properties.fst(32,6-34,6); use=FStar.Vector.Properties.fst(36,4-36,5)
       (= @x1 @x3)))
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

; QUERY ID: (FStar.Vector.Properties.coerce, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt32.add (Term Term) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.Vector.Base.append (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.append@tok (Universe) Term)
(declare-fun FStar.Vector.Base.equal (Universe Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.hide (Universe Term Term) Term)
(declare-fun FStar.Vector.Base.raw_length (Universe Term Term Term) Term)
(declare-fun FStar.Vector.Base.reveal (Universe Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; v1: raw a l1 -> v2: raw a l2 {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32}   -> raw a (FStar.UInt32.add l1 l2)
(declare-fun Tm_arrow_fbe4155df057805f8a8305d1a8697a31 (Universe) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed (Universe Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_709aff84c75b0fff77dcbf3b529649dd (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_a628b92a37db5834da3188049f9912fa (Universe Term Term Term) Term)
(declare-fun Tm_refine_d2a69654af44122e9611da73f4652380 (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.Vector.Base.op_At_Bar; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_001f2d95b5b67c686cde596cc26cd2fa))
  :named @kick_partial_app_001f2d95b5b67c686cde596cc26cd2fa))
; interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u1))
     (and
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x5 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x6 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u1 @x3 @x4 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)
          (FStar.Vector.Base.raw @u1 @x2 (FStar.UInt32.add @x3 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.1))
      (IsTotFun @x0)
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.2))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.3))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.4))
      ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x5 (FStar.Vector.Base.raw @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
  :named FStar.Vector.Base_interpretation_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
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
; Equation for FStar.Vector.Base.equal
;;; Fact-ids: Name FStar.Vector.Base.equal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(114,4-114,9); use=FStar.Vector.Base.fsti(114,4-114,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Base.equal
      @u0
      @x1
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Vector.Base.equal))
  :named equation_FStar.Vector.Base.equal))
; Equation for FStar.Vector.Base.raw_length
;;; Fact-ids: Name FStar.Vector.Base.raw_length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(82,4-82,14); use=FStar.Vector.Base.fsti(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3) (FStar.UInt32.v @x2))
    :pattern ((FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.raw_length))
  :named equation_FStar.Vector.Base.raw_length))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(179,4-179,10); use=FStar.Vector.Base.fsti(179,4-179,10)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Vector.Base.append@tok @u0) (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0))
    :pattern ((FStar.Vector.Base.append@tok @u0))
    :qid function_token_typing_FStar.Vector.Base.append))
  :named function_token_typing_FStar.Vector.Base.append))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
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
; haseq for Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x3 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named haseqTm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; haseq for Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1))))
    :qid haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named haseqTm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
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
; haseq for Tm_refine_709aff84c75b0fff77dcbf3b529649dd
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1))))
    :qid haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_a628b92a37db5834da3188049f9912fa
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(93,10-93,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a628b92a37db5834da3188049f9912fa))
  :named haseqTm_refine_a628b92a37db5834da3188049f9912fa))
; haseq for Tm_refine_d2a69654af44122e9611da73f4652380
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fsti(109,5-109,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1))))
    :qid haseqTm_refine_d2a69654af44122e9611da73f4652380))
  :named haseqTm_refine_d2a69654af44122e9611da73f4652380))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(180,7-185,31); use=FStar.Vector.Base.fsti(180,7-185,31)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fbe4155df057805f8a8305d1a8697a31 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
  :named kinding_Tm_arrow_fbe4155df057805f8a8305d1a8697a31))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
; Lemma: FStar.Vector.Base.hide_reveal
;;; Fact-ids: Name FStar.Vector.Base.hide_reveal; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     ;; def=FStar.Vector.Base.fsti(104,20-104,42); use=FStar.Vector.Base.fsti(104,20-104,42)
     (= (FStar.Vector.Base.hide @u0 @x1 (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)) @x3))
    :pattern ((FStar.Vector.Base.reveal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Vector.Base.hide_reveal))
  :named lemma_FStar.Vector.Base.hide_reveal))
; Lemma: FStar.Vector.Base.reveal_append
;;; Fact-ids: Name FStar.Vector.Base.reveal_append; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x4 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x5 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x2 @x3 @x1)))
     ;; def=FStar.Vector.Base.fsti(241,13-241,70); use=FStar.Vector.Base.fsti(241,13-241,70)
     (=
      (FStar.Vector.Base.reveal
       @u0
       @x1
       (FStar.UInt32.add @x2 @x3)
       (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
      (FStar.Seq.Base.append
       @u0
       @x1
       (FStar.Vector.Base.reveal @u0 @x1 @x2 @x4)
       (FStar.Vector.Base.reveal @u0 @x1 @x3 @x5))))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.Vector.Base.reveal_append))
  :named lemma_FStar.Vector.Base.reveal_append))
; Lemma: FStar.Vector.Base.reveal_hide
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1)))
     ;; def=FStar.Vector.Base.fsti(110,20-110,42); use=FStar.Vector.Base.fsti(110,20-110,42)
     (=
      (FStar.Vector.Base.reveal
       @u0
       @x1
       (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u0 @x1 @x2))
       (FStar.Vector.Base.hide @u0 @x1 @x2))
      @x2))
    :pattern ((FStar.Vector.Base.hide @u0 @x1 @x2))
    :qid lemma_FStar.Vector.Base.reveal_hide))
  :named lemma_FStar.Vector.Base.reveal_hide))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x5 @x4))
      ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(184,17-184,50)
      (Valid
       ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Base.fsti(184,17-184,50)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (BoxInt 32)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_interpretation_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(97,15-97,35); use=FStar.Vector.Base.fsti(97,15-97,35)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_interpretation_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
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
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.UInt32.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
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
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(93,10-93,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a628b92a37db5834da3188049f9912fa @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Base.fsti(93,21-93,46)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (FStar.Vector.Base.raw_length @u2 @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a628b92a37db5834da3188049f9912fa @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a628b92a37db5834da3188049f9912fa))
  :named refinement_interpretation_Tm_refine_a628b92a37db5834da3188049f9912fa))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fsti(109,5-109,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d2a69654af44122e9611da73f4652380 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Vector.Base.fsti(109,15-109,35); use=FStar.Vector.Base.fsti(109,15-109,35)
      (<
       (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d2a69654af44122e9611da73f4652380 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d2a69654af44122e9611da73f4652380))
  :named refinement_interpretation_Tm_refine_d2a69654af44122e9611da73f4652380))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(184,5-184,51); use=FStar.Vector.Base.fsti(184,5-184,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
  :named refinement_kinding_Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(97,5-97,36); use=FStar.Vector.Base.fsti(97,5-97,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
  :named refinement_kinding_Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed))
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
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(93,10-93,48); use=FStar.Vector.Base.fsti(93,10-93,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a628b92a37db5834da3188049f9912fa))
  :named refinement_kinding_Tm_refine_a628b92a37db5834da3188049f9912fa))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.reveal_hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(109,5-109,36); use=FStar.Vector.Base.fsti(109,5-109,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d2a69654af44122e9611da73f4652380 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d2a69654af44122e9611da73f4652380))
  :named refinement_kinding_Tm_refine_d2a69654af44122e9611da73f4652380))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; Name-token correspondence
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(179,4-179,10); use=FStar.Vector.Base.fsti(179,4-179,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Vector.Base.fsti(179,4-179,10); use=FStar.Vector.Base.fsti(179,4-179,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
        @x5)
       (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.append@tok @u0) @x1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Vector.Base.append.1))
    :pattern ((FStar.Vector.Base.append@tok @u0))
    :qid token_correspondence_FStar.Vector.Base.append))
  :named token_correspondence_FStar.Vector.Base.append))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,4-87,7); use=FStar.UInt32.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.add @x0 @x1) (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
    :pattern ((FStar.UInt32.add @x0 @x1))
    :qid typing_FStar.UInt32.add))
  :named typing_FStar.UInt32.add))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.append; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(179,4-179,10); use=FStar.Vector.Base.fsti(179,4-179,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x4 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x5 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 @u0 @x2 @x3 @x1)))
     (HasType
      (FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.add @x2 @x3))))
    :pattern ((FStar.Vector.Base.append @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Vector.Base.append))
  :named typing_FStar.Vector.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.equal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(114,4-114,9); use=FStar.Vector.Base.fsti(114,4-114,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Vector.Base.equal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Vector.Base.equal))
  :named typing_FStar.Vector.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.hide; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(95,4-95,8); use=FStar.Vector.Base.fsti(95,4-95,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_2ae3f2989bcd3d8b52094032e04ce8ed @u0 @x1)))
     (HasType
      (FStar.Vector.Base.hide @u0 @x1 @x2)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.uint_to_t (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Vector.Base.hide @u0 @x1 @x2))
    :qid typing_FStar.Vector.Base.hide))
  :named typing_FStar.Vector.Base.hide))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.raw_length; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(82,4-82,14); use=FStar.Vector.Base.fsti(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((FStar.Vector.Base.raw_length @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.raw_length))
  :named typing_FStar.Vector.Base.raw_length))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.reveal; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(89,4-89,10); use=FStar.Vector.Base.fsti(89,4-89,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType
      (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)
      (Tm_refine_a628b92a37db5834da3188049f9912fa @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Vector.Base.reveal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.reveal))
  :named typing_FStar.Vector.Base.reveal))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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
(declare-fun uu___443 () Universe)
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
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


(declare-fun
 Tm_refine_019fc402bd84be7967a007841f7d3326
 (Universe Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(62,15-64,37); use=FStar.Vector.Properties.fst(69,4-69,78)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_019fc402bd84be7967a007841f7d3326 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_019fc402bd84be7967a007841f7d3326 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_019fc402bd84be7967a007841f7d3326))
  :named refinement_kinding_Tm_refine_019fc402bd84be7967a007841f7d3326))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(62,15-64,37); use=FStar.Vector.Properties.fst(69,4-69,78)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_019fc402bd84be7967a007841f7d3326 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Vector.Properties.fst(62,15-62,34); use=FStar.Vector.Properties.fst(69,4-69,78)
      (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x5 @x6))
      ;; def=FStar.Vector.Properties.fst(63,15-63,58); use=FStar.Vector.Properties.fst(69,4-69,78)
      (Valid
       ;; def=FStar.Vector.Properties.fst(63,15-63,58); use=FStar.Vector.Properties.fst(69,4-69,78)
       (FStar.Vector.Base.equal
        @u2
        @x7
        (FStar.UInt32.add @x5 @x6)
        (FStar.Vector.Base.append @u2 @x7 @x5 @x6 @x8 @x9)
        (FStar.Vector.Base.append @u2 @x7 @x3 @x4 @x10 @x11)))
      ;; def=FStar.Vector.Properties.fst(64,15-64,37); use=FStar.Vector.Properties.fst(69,4-69,78)
      (or
       ;; def=FStar.Vector.Properties.fst(64,16-64,24); use=FStar.Vector.Properties.fst(69,4-69,78)
       (= @x5 @x3)
       ;; def=FStar.Vector.Properties.fst(64,28-64,36); use=FStar.Vector.Properties.fst(69,4-69,78)
       (= @x6 @x4))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_019fc402bd84be7967a007841f7d3326 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_019fc402bd84be7967a007841f7d3326))
  :named refinement_interpretation_Tm_refine_019fc402bd84be7967a007841f7d3326))
; haseq for Tm_refine_019fc402bd84be7967a007841f7d3326
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(62,15-64,37); use=FStar.Vector.Properties.fst(69,4-69,78)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_019fc402bd84be7967a007841f7d3326 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_019fc402bd84be7967a007841f7d3326 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_019fc402bd84be7967a007841f7d3326))
  :named haseqTm_refine_019fc402bd84be7967a007841f7d3326))

(declare-fun
 Tm_refine_68fdf0bcc7144efc14e75ab676536c4e
 (Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(36,69-36,126); use=FStar.Vector.Properties.fst(69,14-69,30)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_68fdf0bcc7144efc14e75ab676536c4e))
  :named refinement_kinding_Tm_refine_68fdf0bcc7144efc14e75ab676536c4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(36,69-36,126); use=FStar.Vector.Properties.fst(69,14-69,30)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(36,79-36,125); use=FStar.Vector.Properties.fst(69,14-69,30)
      (or
       ;; def=FStar.Seq.Properties.fsti(36,79-36,100); use=FStar.Vector.Properties.fst(69,14-69,30)
       (=
        (FStar.Seq.Base.length @u2 @x3 (FStar.Vector.Base.reveal @u2 @x3 @x4 @x5))
        (FStar.Seq.Base.length @u2 @x3 (FStar.Vector.Base.reveal @u2 @x3 @x6 @x7)))
       ;; def=FStar.Seq.Properties.fsti(36,104-36,125); use=FStar.Vector.Properties.fst(69,14-69,30)
       (=
        (FStar.Seq.Base.length @u2 @x3 (FStar.Vector.Base.reveal @u2 @x3 @x8 @x9))
        (FStar.Seq.Base.length @u2 @x3 @x1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_68fdf0bcc7144efc14e75ab676536c4e))
  :named refinement_interpretation_Tm_refine_68fdf0bcc7144efc14e75ab676536c4e))
; haseq for Tm_refine_68fdf0bcc7144efc14e75ab676536c4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(36,69-36,126); use=FStar.Vector.Properties.fst(69,14-69,30)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_68fdf0bcc7144efc14e75ab676536c4e))
  :named haseqTm_refine_68fdf0bcc7144efc14e75ab676536c4e))
; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (m1: FStar.Vector.Base.len_t)
;   (m2: FStar.Vector.Base.len_t)
;   (u1: FStar.Vector.Base.raw a l1)
;   (u2:
;   FStar.Vector.Base.raw a l2
;     {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 <: Prims.prop})
;   (v1: FStar.Vector.Base.raw a m1)
;   (v2:
;   FStar.Vector.Base.raw a m2
;     {FStar.UInt.size (FStar.UInt32.v m1 + FStar.UInt32.v m2) 32 <: Prims.prop}).
;   FStar.UInt.size (FStar.UInt32.v m1 + FStar.UInt32.v m2) 32 /\
;   (forall (pure_result: FStar.UInt32.t).
;       FStar.UInt32.v m1 + FStar.UInt32.v m2 = FStar.UInt32.v pure_result ==>
;       FStar.UInt32.add m1 m2 == pure_result ==>
;       FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32) /\
;   (FStar.UInt32.add m1 m2 = FStar.UInt32.add l1 l2 ==>
;     FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;     (forall (pure_result: FStar.Vector.Base.len_t).
;         FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;         FStar.UInt32.add l1 l2 == pure_result ==>
;         FStar.UInt.size (FStar.UInt32.v m1 + FStar.UInt32.v m2) 32 /\
;         (forall (pure_result: FStar.Vector.Base.len_t).
;             FStar.UInt32.v m1 + FStar.UInt32.v m2 = FStar.UInt32.v pure_result ==>
;             FStar.UInt32.add m1 m2 == pure_result ==>
;             FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;             (forall (pure_result: FStar.UInt32.t).
;                 FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;                 FStar.UInt32.add l1 l2 == pure_result ==>
;                 FStar.UInt32.add m1 m2 == FStar.UInt32.add l1 l2)))) /\
;   (forall (any_result: Prims.prop).
;       (FStar.UInt32.add m1 m2 = FStar.UInt32.add l1 l2) /\
;       FStar.Vector.Base.equal (FStar.Vector.Base.append u1 u2) (FStar.Vector.Base.append v1 v2) /\
;       (l1 == m1 \/ l2 == m2) ==
;       any_result ==>
;       FStar.UInt.size (FStar.UInt32.v m1 + FStar.UInt32.v m2) 32 /\
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v m1 + FStar.UInt32.v m2 = FStar.UInt32.v pure_result ==>
;           FStar.UInt32.add m1 m2 == pure_result ==>
;           FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32) /\
;       (FStar.UInt32.add m1 m2 = FStar.UInt32.add l1 l2 ==>
;         FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;         (forall (pure_result: FStar.Vector.Base.len_t).
;             FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;             FStar.UInt32.add l1 l2 == pure_result ==>
;             FStar.UInt.size (FStar.UInt32.v m1 + FStar.UInt32.v m2) 32 /\
;             (forall (pure_result: FStar.Vector.Base.len_t).
;                 FStar.UInt32.v m1 + FStar.UInt32.v m2 = FStar.UInt32.v pure_result ==>
;                 FStar.UInt32.add m1 m2 == pure_result ==>
;                 FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;                 (forall (pure_result: FStar.UInt32.t).
;                     FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;                     FStar.UInt32.add l1 l2 == pure_result ==>
;                     FStar.UInt32.add m1 m2 == FStar.UInt32.add l1 l2)))) /\
;       (forall (_:
;           Prims.squash (FStar.UInt32.add m1 m2 = FStar.UInt32.add l1 l2 /\
;               FStar.Vector.Base.equal (FStar.Vector.Base.append u1 u2)
;                 (FStar.Vector.Base.append v1 v2) /\ (l1 == m1 \/ l2 == m2))).
;           (* - Could not prove post-condition *)
;           (l1 = m1 /\ l2 = m2 ==> m1 == l1) /\
;           (l1 = m1 /\ l2 = m2 /\ FStar.Vector.Base.equal u1 v1 ==> m2 == l2))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.UInt32.add m1 m2 = FStar.UInt32.add l1 l2 /\
;       FStar.Vector.Base.equal (FStar.Vector.Base.append u1 u2) (FStar.Vector.Base.append v1 v2) /\
;       (l1 == m1 \/ l2 == m2) /\
;       (forall (pure_result: Prims.unit).
;           l1 = m1 /\ l2 = m2 /\ FStar.Vector.Base.equal u1 v1 /\ FStar.Vector.Base.equal u2 v2 ==>
;           p pure_result) ==>
;       (forall (any_result: FStar.Seq.Base.seq a).
;           FStar.Vector.Base.reveal u1 == any_result ==>
;           (forall (any_result: FStar.Seq.Base.seq a).
;               FStar.Vector.Base.reveal u2 == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   FStar.Vector.Base.reveal v1 == any_result ==>
;                   (forall (any_result:
;                       s:
;                       FStar.Seq.Base.seq a
;                         {FStar.Seq.Base.length s = FStar.Vector.Base.raw_length v2}).
;                       FStar.Vector.Base.reveal v2 == any_result ==>
;                       (FStar.Seq.Base.length (FStar.Vector.Base.reveal v2) =
;                         FStar.Vector.Base.raw_length v2 ==>
;                         FStar.Seq.Base.length (FStar.Vector.Base.reveal u1) =
;                         FStar.Seq.Base.length (FStar.Vector.Base.reveal v1) \/
;                         FStar.Seq.Base.length (FStar.Vector.Base.reveal u2) =
;                         FStar.Seq.Base.length (FStar.Vector.Base.reveal v2)) /\
;                       (forall (return_val:
;                           t2:
;                           FStar.Seq.Base.seq a
;                             { FStar.Seq.Base.length (FStar.Vector.Base.reveal u1) =
;                               FStar.Seq.Base.length (FStar.Vector.Base.reveal v1) \/
;                               FStar.Seq.Base.length (FStar.Vector.Base.reveal u2) =
;                               FStar.Seq.Base.length t2 }).
;                           return_val == FStar.Vector.Base.reveal v2 ==>
;                           FStar.Vector.Base.reveal v2 == return_val ==>
;                           FStar.Seq.Base.equal (FStar.Seq.Base.append (FStar.Vector.Base.reveal u1)
;                                 (FStar.Vector.Base.reveal u2))
;                             (FStar.Seq.Base.append (FStar.Vector.Base.reveal v1)
;                                 (FStar.Vector.Base.reveal v2)) /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.Seq.Base.equal (FStar.Vector.Base.reveal u1)
;                                 (FStar.Vector.Base.reveal v1) /\
;                               FStar.Seq.Base.equal (FStar.Vector.Base.reveal u2)
;                                 (FStar.Vector.Base.reveal v2) ==>
;                               p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let append_inj’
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
       (HasType @x0 (Tm_type uu___443))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x5 (FStar.Vector.Base.raw uu___443 @x0 @x1))
       (HasType @x6 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___443 @x1 @x2 @x0))
       (HasType @x7 (FStar.Vector.Base.raw uu___443 @x0 @x3))
       (HasType @x8 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___443 @x3 @x4 @x0)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
        (Valid
         ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
         (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (BoxInt 32))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 (FStar.UInt32.t Dummy_value))
           ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
           (= (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4)) (FStar.UInt32.v @x9))
           ;; def=FStar.Vector.Properties.fst(62,15-63,58); use=FStar.Vector.Properties.fst(69,4-69,78)
           (= (FStar.UInt32.add @x3 @x4) @x9))
          ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
          (or
           label_2
           ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
           (Valid
            ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
            (FStar.UInt.size
             (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
             (BoxInt 32)))))
         :qid @query.1))
       (implies
        ;; def=FStar.Vector.Properties.fst(62,15-62,34); use=FStar.Vector.Properties.fst(69,4-69,78)
        (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x1 @x2))
        ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
        (and
         ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
         (or
          label_3
          ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
          (Valid
           ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
           (FStar.UInt.size
            (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
            (BoxInt 32))))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
         (forall ((@x9 Term))
          (! (implies
            (and
             (HasType @x9 (FStar.Vector.Base.len_t Dummy_value))
             ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
             (= (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)) (FStar.UInt32.v @x9))
             ;; def=FStar.Vector.Base.fsti(114,22-185,29); use=FStar.Vector.Properties.fst(69,4-69,78)
             (= (FStar.UInt32.add @x1 @x2) @x9))
            ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
            (and
             ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
             (or
              label_4
              ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
              (Valid
               ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
               (FStar.UInt.size
                (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                (BoxInt 32))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 (FStar.Vector.Base.len_t Dummy_value))
                 ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (=
                  (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                  (FStar.UInt32.v @x10))
                 ;; def=FStar.Vector.Properties.fst(32,6-32,7); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= (FStar.UInt32.add @x3 @x4) @x10))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                (and
                 ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (or
                  label_5
                  ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                  (Valid
                   ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                   (FStar.UInt.size
                    (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                    (BoxInt 32))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (forall ((@x11 Term))
                  (! (implies
                    (and
                     (HasType @x11 (FStar.UInt32.t Dummy_value))
                     ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (=
                      (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                      (FStar.UInt32.v @x11))
                     ;; def=FStar.Vector.Properties.fst(34,4-63,57); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (= (FStar.UInt32.add @x1 @x2) @x11))
                    ;; def=FStar.Vector.Properties.fst(34,13-34,19); use=FStar.Vector.Properties.fst(63,47-63,57)
                    (or
                     label_6
                     ;; def=FStar.Vector.Properties.fst(34,13-34,19); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x1 @x2))))
                   :qid @query.4))))
               :qid @query.3))))
           :qid @query.2))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(69,4-69,78)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Vector.Properties.fst(69,4-69,78)
           (=
            (Prims.l_and
             (Prims.l_and
              (Prims.b2t
               (Prims.op_Equality
                (FStar.UInt32.t Dummy_value)
                (FStar.UInt32.add @x3 @x4)
                (FStar.UInt32.add @x1 @x2)))
              (FStar.Vector.Base.equal
               uu___443
               @x0
               (FStar.UInt32.add @x1 @x2)
               (FStar.Vector.Base.append uu___443 @x0 @x1 @x2 @x5 @x6)
               (FStar.Vector.Base.append uu___443 @x0 @x3 @x4 @x7 @x8)))
             (Prims.l_or
              (Prims.eq2 U_zero (FStar.Vector.Base.len_t Dummy_value) @x1 @x3)
              (Prims.eq2 U_zero (FStar.Vector.Base.len_t Dummy_value) @x2 @x4)))
            @x9))
          ;; def=FStar.Vector.Properties.fst(69,4-69,78); use=FStar.Vector.Properties.fst(69,4-69,78)
          (and
           ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
           (or
            label_7
            ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
            (Valid
             ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
             (FStar.UInt.size
              (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
              (BoxInt 32))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
           (forall ((@x10 Term))
            (! (implies
              (and
               (HasType @x10 (FStar.UInt32.t Dummy_value))
               ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
               (=
                (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                (FStar.UInt32.v @x10))
               ;; def=FStar.Vector.Properties.fst(60,4-60,9); use=FStar.Vector.Properties.fst(69,4-69,78)
               (= (FStar.UInt32.add @x3 @x4) @x10))
              ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
              (or
               label_8
               ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
               (Valid
                ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                (FStar.UInt.size
                 (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                 (BoxInt 32)))))
             :qid @query.6))
           (implies
            ;; def=FStar.Vector.Properties.fst(62,15-62,34); use=FStar.Vector.Properties.fst(69,4-69,78)
            (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x1 @x2))
            ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
            (and
             ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
             (or
              label_9
              ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
              (Valid
               ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
               (FStar.UInt.size
                (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                (BoxInt 32))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 (FStar.Vector.Base.len_t Dummy_value))
                 ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (=
                  (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                  (FStar.UInt32.v @x10))
                 ;; def=FStar.Vector.Base.fsti(114,22-185,29); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= (FStar.UInt32.add @x1 @x2) @x10))
                ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                (and
                 ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (or
                  label_10
                  ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                  (Valid
                   ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                   (FStar.UInt.size
                    (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                    (BoxInt 32))))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (forall ((@x11 Term))
                  (! (implies
                    (and
                     (HasType @x11 (FStar.Vector.Base.len_t Dummy_value))
                     ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (=
                      (Prims.op_Addition (FStar.UInt32.v @x3) (FStar.UInt32.v @x4))
                      (FStar.UInt32.v @x11))
                     ;; def=FStar.Vector.Properties.fst(32,6-32,7); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (= (FStar.UInt32.add @x3 @x4) @x11))
                    ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                    (and
                     ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (or
                      label_11
                      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                      (Valid
                       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(69,4-69,78)
                       (FStar.UInt.size
                        (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                        (BoxInt 32))))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
                     (forall ((@x12 Term))
                      (! (implies
                        (and
                         (HasType @x12 (FStar.UInt32.t Dummy_value))
                         ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(69,4-69,78)
                         (=
                          (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                          (FStar.UInt32.v @x12))
                         ;; def=FStar.Vector.Properties.fst(34,4-63,57); use=FStar.Vector.Properties.fst(69,4-69,78)
                         (= (FStar.UInt32.add @x1 @x2) @x12))
                        ;; def=FStar.Vector.Properties.fst(34,13-34,19); use=FStar.Vector.Properties.fst(60,4-60,9)
                        (or
                         label_12
                         ;; def=FStar.Vector.Properties.fst(34,13-34,19); use=FStar.Vector.Properties.fst(69,4-69,78)
                         (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x1 @x2))))
                       :qid @query.9))))
                   :qid @query.8))))
               :qid @query.7))))
           ;; def=FStar.Vector.Properties.fst(69,4-69,78); use=FStar.Vector.Properties.fst(69,4-69,78)
           (forall ((@x10 Term))
            (! (implies
              (HasType
               @x10
               (Tm_refine_019fc402bd84be7967a007841f7d3326
                uu___443
                @x3
                @x4
                @x1
                @x2
                @x0
                @x5
                @x6
                @x7
                @x8))
              ;; def=FStar.Vector.Properties.fst(58,5-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
              (and
               (implies
                ;; def=FStar.Vector.Properties.fst(65,14-66,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                (and
                 ;; def=FStar.Vector.Properties.fst(65,14-65,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x1 @x3)
                 ;; def=FStar.Vector.Properties.fst(66,14-66,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x2 @x4))
                ;; def=FStar.Vector.Properties.fst(52,6-54,8); use=FStar.Vector.Properties.fst(67,23-67,25)
                (or
                 label_13
                 ;; def=FStar.Vector.Properties.fst(52,6-54,8); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x3 @x1)))
               (implies
                ;; def=FStar.Vector.Properties.fst(65,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                (and
                 ;; def=FStar.Vector.Properties.fst(65,14-65,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x1 @x3)
                 ;; def=FStar.Vector.Properties.fst(66,14-66,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x2 @x4)
                 ;; def=FStar.Vector.Properties.fst(67,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (Valid
                  ;; def=FStar.Vector.Properties.fst(67,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                  (FStar.Vector.Base.equal uu___443 @x0 @x1 @x5 @x7)))
                ;; def=FStar.Vector.Properties.fst(53,6-55,8); use=FStar.Vector.Properties.fst(68,23-68,25)
                (or
                 label_14
                 ;; def=FStar.Vector.Properties.fst(53,6-55,8); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= @x4 @x2)))))
             :qid @query.10))))
         :qid @query.5))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Vector.Properties.fst(62,15-62,34); use=FStar.Vector.Properties.fst(69,4-69,78)
           (= (FStar.UInt32.add @x3 @x4) (FStar.UInt32.add @x1 @x2))
           ;; def=FStar.Vector.Properties.fst(63,15-63,58); use=FStar.Vector.Properties.fst(69,4-69,78)
           (Valid
            ;; def=FStar.Vector.Properties.fst(63,15-63,58); use=FStar.Vector.Properties.fst(69,4-69,78)
            (FStar.Vector.Base.equal
             uu___443
             @x0
             (FStar.UInt32.add @x1 @x2)
             (FStar.Vector.Base.append uu___443 @x0 @x1 @x2 @x5 @x6)
             (FStar.Vector.Base.append uu___443 @x0 @x3 @x4 @x7 @x8)))
           ;; def=FStar.Vector.Properties.fst(64,15-64,37); use=FStar.Vector.Properties.fst(69,4-69,78)
           (or
            ;; def=FStar.Vector.Properties.fst(64,16-64,24); use=FStar.Vector.Properties.fst(69,4-69,78)
            (= @x1 @x3)
            ;; def=FStar.Vector.Properties.fst(64,28-64,36); use=FStar.Vector.Properties.fst(69,4-69,78)
            (= @x2 @x4))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,4-69,78)
           (forall ((@x10 Term))
            (! (implies
              (and
               (or label_15 (HasType @x10 Prims.unit))
               ;; def=FStar.Vector.Properties.fst(65,14-65,21); use=FStar.Vector.Properties.fst(69,4-69,78)
               (or
                label_16
                ;; def=FStar.Vector.Properties.fst(65,14-65,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                (= @x1 @x3))
               ;; def=FStar.Vector.Properties.fst(66,14-66,21); use=FStar.Vector.Properties.fst(69,4-69,78)
               (or
                label_17
                ;; def=FStar.Vector.Properties.fst(66,14-66,21); use=FStar.Vector.Properties.fst(69,4-69,78)
                (= @x2 @x4))
               ;; def=FStar.Vector.Properties.fst(67,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
               (or
                label_18
                ;; def=FStar.Vector.Properties.fst(67,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                (Valid
                 ;; def=FStar.Vector.Properties.fst(67,14-67,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (FStar.Vector.Base.equal uu___443 @x0 @x1 @x5 @x7)))
               ;; def=FStar.Vector.Properties.fst(68,14-68,25); use=FStar.Vector.Properties.fst(69,4-69,78)
               (or
                label_19
                ;; def=FStar.Vector.Properties.fst(68,14-68,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                (Valid
                 ;; def=FStar.Vector.Properties.fst(68,14-68,25); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (FStar.Vector.Base.equal uu___443 @x0 @x2 @x6 @x8))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,4-69,78)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,4-69,78)
               (ApplyTT @x9 @x10)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,4-69,78)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,4-69,78)
                (ApplyTT @x9 @x10)))
             :qid @query.12)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(69,4-69,78)
          (forall ((@x10 Term))
           (! (implies
             (and
              (HasType @x10 (FStar.Seq.Base.seq uu___443 @x0))
              ;; def=FStar.Seq.Properties.fsti(36,33-36,35); use=FStar.Vector.Properties.fst(69,4-69,78)
              (= (FStar.Vector.Base.reveal uu___443 @x0 @x1 @x5) @x10))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(69,4-69,78)
             (forall ((@x11 Term))
              (! (implies
                (and
                 (HasType @x11 (FStar.Seq.Base.seq uu___443 @x0))
                 ;; def=FStar.Seq.Properties.fsti(36,45-36,47); use=FStar.Vector.Properties.fst(69,4-69,78)
                 (= (FStar.Vector.Base.reveal uu___443 @x0 @x2 @x6) @x11))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(69,4-69,78)
                (forall ((@x12 Term))
                 (! (implies
                   (and
                    (HasType @x12 (FStar.Seq.Base.seq uu___443 @x0))
                    ;; def=FStar.Seq.Properties.fsti(36,57-36,59); use=FStar.Vector.Properties.fst(69,4-69,78)
                    (= (FStar.Vector.Base.reveal uu___443 @x0 @x3 @x7) @x12))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(69,4-69,78)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (Tm_refine_a628b92a37db5834da3188049f9912fa uu___443 @x0 @x4 @x8))
                       ;; def=FStar.Seq.Properties.fsti(36,69-36,126); use=FStar.Vector.Properties.fst(69,14-69,78)
                       (= (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8) @x13))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(69,4-69,78)
                      (and
                       (implies
                        ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Properties.fst(69,67-69,78)
                        (=
                         (FStar.Seq.Base.length
                          uu___443
                          @x0
                          (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8))
                         (FStar.Vector.Base.raw_length uu___443 @x0 @x4 @x8))
                        ;; def=FStar.Seq.Properties.fsti(36,79-36,125); use=FStar.Vector.Properties.fst(69,67-69,78)
                        (or
                         label_20
                         ;; def=FStar.Seq.Properties.fsti(36,79-36,100); use=FStar.Vector.Properties.fst(69,67-69,78)
                         (=
                          (FStar.Seq.Base.length
                           uu___443
                           @x0
                           (FStar.Vector.Base.reveal uu___443 @x0 @x1 @x5))
                          (FStar.Seq.Base.length
                           uu___443
                           @x0
                           (FStar.Vector.Base.reveal uu___443 @x0 @x3 @x7)))
                         ;; def=FStar.Seq.Properties.fsti(36,104-36,125); use=FStar.Vector.Properties.fst(69,67-69,78)
                         (=
                          (FStar.Seq.Base.length
                           uu___443
                           @x0
                           (FStar.Vector.Base.reveal uu___443 @x0 @x2 @x6))
                          (FStar.Seq.Base.length
                           uu___443
                           @x0
                           (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8)))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Properties.fst(69,4-69,78)
                       (forall ((@x14 Term))
                        (! (implies
                          (and
                           (HasType
                            @x14
                            (Tm_refine_68fdf0bcc7144efc14e75ab676536c4e
                             uu___443
                             @x0
                             @x1
                             @x5
                             @x3
                             @x7
                             @x2
                             @x6))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Properties.fst(69,4-69,78)
                           (= @x14 (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8))
                           ;; def=FStar.Seq.Properties.fsti(36,69-36,71); use=FStar.Vector.Properties.fst(69,4-69,78)
                           (= (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8) @x14))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(69,14-69,30)
                          (and
                           ;; def=FStar.Seq.Properties.fsti(37,21-37,58); use=FStar.Vector.Properties.fst(69,14-69,30)
                           (or
                            label_21
                            ;; def=FStar.Seq.Properties.fsti(37,21-37,58); use=FStar.Vector.Properties.fst(69,14-69,30)
                            (Valid
                             ;; def=FStar.Seq.Properties.fsti(37,21-37,58); use=FStar.Vector.Properties.fst(69,14-69,30)
                             (FStar.Seq.Base.equal
                              uu___443
                              @x0
                              (FStar.Seq.Base.append
                               uu___443
                               @x0
                               (FStar.Vector.Base.reveal uu___443 @x0 @x1 @x5)
                               (FStar.Vector.Base.reveal uu___443 @x0 @x2 @x6))
                              (FStar.Seq.Base.append
                               uu___443
                               @x0
                               (FStar.Vector.Base.reveal uu___443 @x0 @x3 @x7)
                               (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8)))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(69,14-69,30)
                           (forall ((@x15 Term))
                            (! (implies
                              (and
                               (HasType @x15 Prims.unit)
                               ;; def=FStar.Seq.Properties.fsti(38,21-38,32); use=FStar.Vector.Properties.fst(69,14-69,30)
                               (Valid
                                ;; def=FStar.Seq.Properties.fsti(38,21-38,32); use=FStar.Vector.Properties.fst(69,14-69,30)
                                (FStar.Seq.Base.equal
                                 uu___443
                                 @x0
                                 (FStar.Vector.Base.reveal uu___443 @x0 @x1 @x5)
                                 (FStar.Vector.Base.reveal uu___443 @x0 @x3 @x7)))
                               ;; def=FStar.Seq.Properties.fsti(38,36-38,47); use=FStar.Vector.Properties.fst(69,14-69,30)
                               (Valid
                                ;; def=FStar.Seq.Properties.fsti(38,36-38,47); use=FStar.Vector.Properties.fst(69,14-69,30)
                                (FStar.Seq.Base.equal
                                 uu___443
                                 @x0
                                 (FStar.Vector.Base.reveal uu___443 @x0 @x2 @x6)
                                 (FStar.Vector.Base.reveal uu___443 @x0 @x4 @x8))))
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,14-69,30)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(69,14-69,30)
                               (ApplyTT @x9 @x15)))
                             :qid @query.18))))
                         :qid @query.17))))
                     :qid @query.16)))
                  :qid @query.15)))
               :qid @query.14)))
            :qid @query.13)))
         :qid @query.11))))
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
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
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

; QUERY ID: (FStar.Vector.Properties.append_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(71,19-71,39); use=FStar.Vector.Properties.fst(71,19-71,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(71,29-71,37)
      (not (= @x1 (FStar.UInt32.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
    :qid refinement_interpretation_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
  :named refinement_interpretation_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
; haseq for Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
   (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
  :named haseqTm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t{l <> (0ul <: FStar.UInt32.t)})
;   (v: FStar.Vector.Base.raw a l).
;   (* - Could not prove post-condition *) 0 < FStar.UInt32.v l
; Context: While encoding a query
; While typechecking the top-level declaration ‘let head’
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
       (HasType @x0 (Tm_type uu___45))
       (HasType @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
       (HasType @x2 (FStar.Vector.Base.raw uu___45 @x0 @x1)))
      ;; def=FStar.Vector.Base.fsti(139,12-139,29); use=FStar.Vector.Properties.fst(73,7-73,10)
      (or
       label_1
       ;; def=FStar.Vector.Base.fsti(139,12-139,29); use=FStar.Vector.Properties.fst(73,7-73,10)
       (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))))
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

; QUERY ID: (FStar.Vector.Properties.head, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b () Term)
; haseq for Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b
;;; Fact-ids: Name FStar.Vector.Properties.head; Namespace FStar.Vector.Properties
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
   (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
  :named haseqTm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Properties.head; Namespace FStar.Vector.Properties
(assert
 (! ;; def=FStar.Vector.Properties.fst(71,19-71,39); use=FStar.Vector.Properties.fst(71,19-71,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(71,29-71,37)
      (not (= @x1 (FStar.UInt32.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
    :qid refinement_interpretation_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
  :named refinement_interpretation_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Properties.head; Namespace FStar.Vector.Properties
(assert
 (! (HasType Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b))
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (l: FStar.Vector.Base.len_t{l <> (0ul <: FStar.UInt32.t)})
;   (v: FStar.Vector.Base.raw a l).
;   FStar.UInt.size (FStar.UInt32.v l - 1) 32 /\
;   (l <> (0ul <: FStar.UInt32.t) ==> 1 <= FStar.UInt32.v l /\ FStar.UInt32.v l <= FStar.UInt32.v l)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tail’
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
       (HasType @x0 (Tm_type uu___73))
       (HasType @x1 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
       (HasType @x2 (FStar.Vector.Base.raw uu___73 @x0 @x1)))
      ;; def=FStar.Vector.Properties.fst(75,21-75,22); use=FStar.Vector.Properties.fst(77,4-77,15)
      (and
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(77,4-77,15)
       (or
        label_1
        ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(77,4-77,15)
        (Valid
         ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(77,4-77,15)
         (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt32.v @x1) (BoxInt 1)) (BoxInt 32))))
       (implies
        ;; def=FStar.Vector.Properties.fst(75,29-75,37); use=FStar.Vector.Properties.fst(77,14-77,15)
        (not (= @x1 (FStar.UInt32.uint_to_t (BoxInt 0))))
        ;; def=FStar.Vector.Base.fsti(199,18-199,42); use=FStar.Vector.Properties.fst(77,14-77,15)
        (and
         ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Properties.fst(77,14-77,15)
         (or
          label_2
          ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Properties.fst(77,14-77,15)
          (<= (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 (FStar.UInt32.v @x1))))
         ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Properties.fst(77,14-77,15)
         (or
          label_3
          ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Properties.fst(77,14-77,15)
          (<= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x1))))))))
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

; QUERY ID: (FStar.Vector.Properties.tail, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Vector.Base.index (Universe Term Term Term Term) Term)
(declare-fun FStar.Vector.Base.index@tok (Universe) Term)
(declare-fun FStar.Vector.Base.index_t (Universe Term Term Term) Term)
(declare-fun FStar.Vector.Properties.head (Universe Term Term Term) Term)
; v: raw a l -> i: index_t v -> a
(declare-fun Tm_arrow_e2aba330061f43543fb71634e89ad571 (Universe) Term)
(declare-fun Tm_refine_f3080e81a4dd93e82001f564d4804c78 (Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Vector.Base.op_String_Access; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f441ccb6634eda300b27e230297051b3))
  :named @kick_partial_app_f441ccb6634eda300b27e230297051b3))
; interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u1))
     (and
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3))
          (HasType @x5 (FStar.Vector.Base.index_t @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.1))
      (IsTotFun @x0)
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.2))
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Vector.Base.len_t Dummy_value)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.3))
      ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Vector.Base.len_t Dummy_value))
          (HasType @x4 (FStar.Vector.Base.raw @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u1)))
    :qid FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571))
  :named FStar.Vector.Base_interpretation_Tm_arrow_e2aba330061f43543fb71634e89ad571))
; Equation for FStar.Vector.Base.index_t
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(138,4-138,11); use=FStar.Vector.Base.fsti(138,4-138,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3)
     (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2))
    :pattern ((FStar.Vector.Base.index_t @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Base.index_t))
  :named equation_FStar.Vector.Base.index_t))
; Equation for FStar.Vector.Properties.head
;;; Fact-ids: Name FStar.Vector.Properties.head; Namespace FStar.Vector.Properties
(assert
 (! ;; def=FStar.Vector.Properties.fst(71,4-71,8); use=FStar.Vector.Properties.fst(71,4-71,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Properties.head @u0 @x1 @x2 @x3)
     (FStar.Vector.Base.index @u0 @x1 @x2 @x3 (FStar.UInt32.uint_to_t (BoxInt 0))))
    :pattern ((FStar.Vector.Properties.head @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Properties.head))
  :named equation_FStar.Vector.Properties.head))
; function token typing
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(150,4-150,9); use=FStar.Vector.Base.fsti(150,4-150,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Vector.Base.index@tok @u0) (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0))
    :pattern ((FStar.Vector.Base.index@tok @u0))
    :qid function_token_typing_FStar.Vector.Base.index))
  :named function_token_typing_FStar.Vector.Base.index))
; haseq for Tm_refine_f3080e81a4dd93e82001f564d4804c78
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0))))
    :qid haseqTm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named haseqTm_refine_f3080e81a4dd93e82001f564d4804c78))
; kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(151,5-154,16); use=FStar.Vector.Base.fsti(151,7-155,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e2aba330061f43543fb71634e89ad571 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571))
  :named kinding_Tm_arrow_e2aba330061f43543fb71634e89ad571))
; Lemma: FStar.Vector.Base.reveal_index
;;; Fact-ids: Name FStar.Vector.Base.reveal_index; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3)))
     ;; def=FStar.Vector.Base.fsti(221,13-221,54); use=FStar.Vector.Base.fsti(221,13-221,54)
     (=
      (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4)
      (FStar.Seq.Base.index @u0 @x1 (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3) (FStar.UInt32.v @x4))))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Vector.Base.reveal_index))
  :named lemma_FStar.Vector.Base.reveal_index))
; refinement_interpretation
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(139,12-139,29); use=FStar.Vector.Base.fsti(139,12-139,29)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x2)))
    :qid refinement_interpretation_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named refinement_interpretation_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(139,4-139,30); use=FStar.Vector.Base.fsti(139,4-139,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3080e81a4dd93e82001f564d4804c78 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
  :named refinement_kinding_Tm_refine_f3080e81a4dd93e82001f564d4804c78))
; Name-token correspondence
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(150,4-150,9); use=FStar.Vector.Base.fsti(150,4-150,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Vector.Base.fsti(150,4-150,9); use=FStar.Vector.Base.fsti(150,4-150,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Vector.Base.index@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Vector.Base.index.1))
    :pattern ((FStar.Vector.Base.index@tok @u0))
    :qid token_correspondence_FStar.Vector.Base.index))
  :named token_correspondence_FStar.Vector.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.index; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(150,4-150,9); use=FStar.Vector.Base.fsti(150,4-150,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3)))
     (HasType (FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Vector.Base.index @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Vector.Base.index))
  :named typing_FStar.Vector.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.index_t; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(138,4-138,11); use=FStar.Vector.Base.fsti(138,4-138,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Base.index_t @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((FStar.Vector.Base.index_t @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Base.index_t))
  :named typing_FStar.Vector.Base.index_t))
; free var typing
;;; Fact-ids: Name FStar.Vector.Properties.head; Namespace FStar.Vector.Properties
(assert
 (! ;; def=FStar.Vector.Properties.fst(71,4-71,8); use=FStar.Vector.Properties.fst(71,4-71,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType (FStar.Vector.Properties.head @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Vector.Properties.head @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Properties.head))
  :named typing_FStar.Vector.Properties.head))
(push) ;; push{1
; universe local constant
(declare-fun uu___125 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(83,4-83,28); use=FStar.Vector.Properties.fst(83,4-83,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named refinement_kinding_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(83,4-83,28); use=FStar.Vector.Properties.fst(83,4-83,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x4 @x3))
      ;; def=FStar.Vector.Properties.fst(83,17-83,26); use=FStar.Vector.Properties.fst(83,17-83,26)
      (not (= @x3 (FStar.UInt32.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named refinement_interpretation_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
; haseq for Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(83,4-83,28); use=FStar.Vector.Properties.fst(83,4-83,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x2 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2))))
    :qid haseqTm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named haseqTm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(85,4-86,40); use=FStar.Vector.Properties.fst(87,4-87,6)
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

; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1 {l1 <> (0ul <: FStar.UInt32.t)})
;   (v2:
;   FStar.Vector.Base.raw a l2
;     {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 <: Prims.prop}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;           FStar.UInt32.add l1 l2 == pure_result ==>
;           FStar.UInt32.add l1 l2 <> (0ul <: FStar.UInt32.t) /\
;           (forall (return_val: l: FStar.Vector.Base.len_t{l <> (0ul <: FStar.UInt32.t)}).
;               return_val == FStar.UInt32.add l1 l2 ==>
;               FStar.UInt32.add l1 l2 == return_val ==>
;               (forall (any_result: a).
;                   FStar.Vector.Properties.head (FStar.Vector.Base.append v1 v2) == any_result ==>
;                   l1 <> (0ul <: FStar.UInt32.t))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Vector.Properties.head (FStar.Vector.Base.append v1 v2) ==
;           FStar.Vector.Properties.head v1 ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let head_append’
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
       (HasType @x0 (Tm_type uu___125))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 uu___125 @x1 @x0))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___125 @x1 @x2 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Vector.Properties.fst(87,4-87,6); use=FStar.Vector.Properties.fst(87,4-87,6)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(87,4-87,6)
          (and
           ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(86,13-86,39)
           (or
            label_1
            ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(87,4-87,6)
            (Valid
             ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(87,4-87,6)
             (FStar.UInt.size
              (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
              (BoxInt 32))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(87,4-87,6)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (FStar.UInt32.t Dummy_value))
               ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(87,4-87,6)
               (= (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)) (FStar.UInt32.v @x6))
               ;; def=FStar.Vector.Properties.fst(71,19-71,39); use=FStar.Vector.Properties.fst(87,4-87,6)
               (= (FStar.UInt32.add @x1 @x2) @x6))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(87,4-87,6)
              (and
               ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(86,22-86,24)
               (or
                label_2
                ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(87,4-87,6)
                (not (= (FStar.UInt32.add @x1 @x2) (FStar.UInt32.uint_to_t (BoxInt 0)))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Properties.fst(87,4-87,6)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Properties.fst(87,4-87,6)
                   (= @x7 (FStar.UInt32.add @x1 @x2))
                   ;; def=FStar.Vector.Properties.fst(71,21-71,22); use=FStar.Vector.Properties.fst(87,4-87,6)
                   (= (FStar.UInt32.add @x1 @x2) @x7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(87,4-87,6)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 @x0)
                      ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Properties.fst(87,4-87,6)
                      (=
                       (FStar.Vector.Properties.head
                        uu___125
                        @x0
                        (FStar.UInt32.add @x1 @x2)
                        (FStar.Vector.Base.append uu___125 @x0 @x1 @x2 @x3 @x4))
                       @x8))
                     ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(83,14-83,16)
                     (or
                      label_3
                      ;; def=FStar.Vector.Properties.fst(71,29-71,37); use=FStar.Vector.Properties.fst(87,4-87,6)
                      (not (= @x1 (FStar.UInt32.uint_to_t (BoxInt 0))))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(87,4-87,6)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_4 (HasType @x6 Prims.unit))
               ;; def=FStar.Vector.Properties.fst(86,13-86,39); use=FStar.Vector.Properties.fst(87,4-87,6)
               (or
                label_5
                ;; def=FStar.Vector.Properties.fst(86,13-86,39); use=FStar.Vector.Properties.fst(87,4-87,6)
                (=
                 (FStar.Vector.Properties.head
                  uu___125
                  @x0
                  (FStar.UInt32.add @x1 @x2)
                  (FStar.Vector.Base.append uu___125 @x0 @x1 @x2 @x3 @x4))
                 (FStar.Vector.Properties.head uu___125 @x0 @x1 @x3))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(87,4-87,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(87,4-87,6)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(87,4-87,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(87,4-87,6)
                (ApplyTT @x5 @x6)))
             :qid @query.6)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x5 @x6)))
            :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Vector.Properties.head_append, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun FStar.UInt32.sub (Term Term) Term)
(declare-fun FStar.Vector.Base.sub (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Vector.Properties.tail (Universe Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_106e462027263d0b45b481cd5a03bbe6 (Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_aa4b3d268075d84252df525db1f85524 (Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Equation for FStar.Seq.Properties.tail
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.tail @u0 @x1 @x2)
     (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 1) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.tail))
  :named equation_FStar.Seq.Properties.tail))
; Equation for FStar.Vector.Properties.tail
;;; Fact-ids: Name FStar.Vector.Properties.tail; Namespace FStar.Vector.Properties
(assert
 (! ;; def=FStar.Vector.Properties.fst(75,4-75,8); use=FStar.Vector.Properties.fst(75,4-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Vector.Properties.tail @u0 @x1 @x2 @x3)
     (FStar.Vector.Base.sub @u0 @x1 @x2 @x3 (FStar.UInt32.uint_to_t (BoxInt 1)) @x2))
    :pattern ((FStar.Vector.Properties.tail @u0 @x1 @x2 @x3))
    :qid equation_FStar.Vector.Properties.tail))
  :named equation_FStar.Vector.Properties.tail))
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
; haseq for Tm_refine_106e462027263d0b45b481cd5a03bbe6
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Vector.Base.len_t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1))))
    :qid haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named haseqTm_refine_106e462027263d0b45b481cd5a03bbe6))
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
; haseq for Tm_refine_2ba3c396db0f8da46e306c3240572295
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
  :named haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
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
; haseq for Tm_refine_aa4b3d268075d84252df525db1f85524
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1))))
    :qid haseqTm_refine_aa4b3d268075d84252df525db1f85524))
  :named haseqTm_refine_aa4b3d268075d84252df525db1f85524))
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
; Lemma: FStar.Seq.Properties.lemma_tail_slice
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(279,11-279,52); use=FStar.Seq.Properties.fsti(279,11-279,52)
     (=
      (FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 (BoxInt 1)) @x4)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Properties.lemma_tail_slice))
  :named lemma_FStar.Seq.Properties.lemma_tail_slice))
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
; Lemma: FStar.Vector.Base.reveal_sub
;;; Fact-ids: Name FStar.Vector.Base.reveal_sub; Namespace FStar.Vector.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x5 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x4 @x2)))
     ;; def=FStar.Vector.Base.fsti(251,13-251,75); use=FStar.Vector.Base.fsti(251,13-251,75)
     (=
      (FStar.Vector.Base.reveal
       @u0
       @x1
       (FStar.UInt32.sub @x5 @x4)
       (FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5))
      (FStar.Seq.Base.slice
       @u0
       @x1
       (FStar.Vector.Base.reveal @u0 @x1 @x2 @x3)
       (FStar.UInt32.v @x4)
       (FStar.UInt32.v @x5))))
    :pattern ((FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.Vector.Base.reveal_sub))
  :named lemma_FStar.Vector.Base.reveal_sub))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.len_t Dummy_value))
      ;; def=FStar.Vector.Base.fsti(199,18-199,28); use=FStar.Vector.Base.fsti(199,18-199,28)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (FStar.UInt32.v @x1)))
      ;; def=FStar.Vector.Base.fsti(199,32-199,42); use=FStar.Vector.Base.fsti(199,32-199,42)
      (<= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (FStar.UInt32.v @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_interpretation_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt32.fsti(117,21-117,36)
      (= (Prims.op_Subtraction (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(199,5-199,44); use=FStar.Vector.Base.fsti(199,5-199,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
  :named refinement_kinding_Tm_refine_106e462027263d0b45b481cd5a03bbe6))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.tail @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.tail))
  :named typing_FStar.Seq.Properties.tail))
; free var typing
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,4-115,7); use=FStar.UInt32.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
      (Valid
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
       (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.sub @x0 @x1) (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
    :pattern ((FStar.UInt32.sub @x0 @x1))
    :qid typing_FStar.UInt32.sub))
  :named typing_FStar.UInt32.sub))
; free var typing
;;; Fact-ids: Name FStar.Vector.Base.sub; Namespace FStar.Vector.Base
(assert
 (! ;; def=FStar.Vector.Base.fsti(194,4-194,7); use=FStar.Vector.Base.fsti(194,4-194,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2))
      (HasType @x4 (FStar.Vector.Base.len_t Dummy_value))
      (HasType @x5 (Tm_refine_106e462027263d0b45b481cd5a03bbe6 @x4 @x2)))
     (HasType
      (FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.sub @x5 @x4))))
    :pattern ((FStar.Vector.Base.sub @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Vector.Base.sub))
  :named typing_FStar.Vector.Base.sub))
; free var typing
;;; Fact-ids: Name FStar.Vector.Properties.tail; Namespace FStar.Vector.Properties
(assert
 (! ;; def=FStar.Vector.Properties.fst(75,4-75,8); use=FStar.Vector.Properties.fst(75,4-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
      (HasType @x3 (FStar.Vector.Base.raw @u0 @x1 @x2)))
     (HasType
      (FStar.Vector.Properties.tail @u0 @x1 @x2 @x3)
      (FStar.Vector.Base.raw @u0 @x1 (FStar.UInt32.sub @x2 (FStar.UInt32.uint_to_t (BoxInt 1))))))
    :pattern ((FStar.Vector.Properties.tail @u0 @x1 @x2 @x3))
    :qid typing_FStar.Vector.Properties.tail))
  :named typing_FStar.Vector.Properties.tail))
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
; universe local constant
(declare-fun uu___212 () Universe)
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
(declare-fun Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(93,4-93,28); use=FStar.Vector.Properties.fst(93,4-93,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named refinement_kinding_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(93,4-93,28); use=FStar.Vector.Properties.fst(93,4-93,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Vector.Base.raw @u2 @x4 @x3))
      ;; def=FStar.Vector.Properties.fst(93,17-93,26); use=FStar.Vector.Properties.fst(93,17-93,26)
      (not (= @x3 (FStar.UInt32.uint_to_t (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named refinement_interpretation_Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
; haseq for Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(93,4-93,28); use=FStar.Vector.Properties.fst(93,4-93,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Vector.Base.raw @u0 @x2 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 @u0 @x1 @x2))))
    :qid haseqTm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))
  :named haseqTm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Vector.Properties.fst(95,4-96,44); use=FStar.Vector.Properties.fst(97,4-97,49)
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




; Encoding query formula : forall (a: Type)
;   (l1: FStar.Vector.Base.len_t)
;   (l2: FStar.Vector.Base.len_t)
;   (v1: FStar.Vector.Base.raw a l1 {l1 <> (0ul <: FStar.UInt32.t)})
;   (v2:
;   FStar.Vector.Base.raw a l2
;     {FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 <: Prims.prop}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;           FStar.UInt32.add l1 l2 == pure_result ==>
;           FStar.UInt.size (FStar.UInt32.v (FStar.UInt32.add l1 l2) - 1) 32 /\
;           (forall (pure_result: FStar.UInt32.t).
;               FStar.UInt32.v (FStar.UInt32.add l1 l2) - 1 = FStar.UInt32.v pure_result ==>
;               FStar.UInt32.sub (FStar.UInt32.add l1 l2) (1ul <: FStar.UInt32.t) == pure_result ==>
;               (forall (any_result: Type).
;                   FStar.Vector.Base.raw a
;                     (FStar.UInt32.sub (FStar.UInt32.add l1 l2) (1ul <: FStar.UInt32.t)) ==
;                   any_result ==>
;                   FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2) 32 /\
;                   (forall (pure_result: FStar.UInt32.t).
;                       FStar.UInt32.v l1 + FStar.UInt32.v l2 = FStar.UInt32.v pure_result ==>
;                       FStar.UInt32.add l1 l2 == pure_result ==>
;                       FStar.UInt32.add l1 l2 <> (0ul <: FStar.UInt32.t) /\
;                       (forall (return_val: l: FStar.Vector.Base.len_t{l <> (0ul <: FStar.UInt32.t)})
;                         .
;                           return_val == FStar.UInt32.add l1 l2 ==>
;                           FStar.UInt32.add l1 l2 == return_val ==>
;                           (forall (any_result:
;                               FStar.Vector.Base.raw a
;                                 (FStar.UInt32.sub (FStar.UInt32.add l1 l2) (1ul <: FStar.UInt32.t)))
;                             .
;                               FStar.Vector.Properties.tail (FStar.Vector.Base.append v1 v2) ==
;                               any_result ==>
;                               FStar.UInt.size (FStar.UInt32.v l1 - 1) 32 /\
;                               (forall (pure_result: FStar.Vector.Base.len_t).
;                                   FStar.UInt32.v l1 - 1 = FStar.UInt32.v pure_result ==>
;                                   FStar.UInt32.sub l1 (1ul <: FStar.UInt32.t) == pure_result ==>
;                                   l1 <> (0ul <: FStar.UInt32.t) /\
;                                   (forall (any_result: FStar.Vector.Base.len_t).
;                                       l1 == any_result ==>
;                                       (forall (any_result:
;                                           FStar.Vector.Base.raw a
;                                             (FStar.UInt32.sub l1 (1ul <: FStar.UInt32.t))).
;                                           FStar.Vector.Properties.tail v1 == any_result ==>
;                                           (FStar.UInt.size (FStar.UInt32.v l1 + FStar.UInt32.v l2)
;                                               32 ==>
;                                             FStar.UInt.size (FStar.UInt32.v (FStar.UInt32.sub l1
;                                                       (1ul <: FStar.UInt32.t)) +
;                                                 FStar.UInt32.v l2)
;                                               32) /\
;                                           (forall (any_result:
;                                               v2:
;                                               FStar.Vector.Base.raw a l2
;                                                 { FStar.UInt.size (FStar.UInt32.v l1 +
;                                                       FStar.UInt32.v l2)
;                                                     32
;                                                   <:
;                                                   Prims.prop }).
;                                               v2 == any_result ==>
;                                               (forall (any_result:
;                                                   FStar.Vector.Base.raw a
;                                                     (FStar.UInt32.add (FStar.UInt32.sub l1
;                                                             (1ul <: FStar.UInt32.t))
;                                                         l2)).
;                                                   FStar.Vector.Base.append (FStar.Vector.Properties.tail
;                                                         v1)
;                                                     v2 ==
;                                                   any_result ==>
;                                                   FStar.UInt32.add (FStar.UInt32.sub l1
;                                                         (1ul <: FStar.UInt32.t))
;                                                     l2 ==
;                                                   FStar.UInt32.sub (FStar.UInt32.add l1 l2)
;                                                     (1ul <: FStar.UInt32.t))))))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Vector.Properties.tail (FStar.Vector.Base.append v1 v2) ==
;           FStar.Vector.Base.append (FStar.Vector.Properties.tail v1) v2 ==>
;           p pure_result) ==>
;       (forall (any_result:
;           s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s = FStar.Vector.Base.raw_length v1}).
;           FStar.Vector.Base.reveal v1 == any_result ==>
;           (FStar.Seq.Base.length (FStar.Vector.Base.reveal v1) = FStar.Vector.Base.raw_length v1 ==>
;             FStar.Seq.Base.length (FStar.Vector.Base.reveal v1) > 0) /\
;           (forall (return_val: s1: FStar.Seq.Base.seq a {FStar.Seq.Base.length s1 > 0}).
;               return_val == FStar.Vector.Base.reveal v1 ==>
;               FStar.Vector.Base.reveal v1 == return_val ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   FStar.Vector.Base.reveal v2 == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.Seq.Properties.tail (FStar.Seq.Base.append (FStar.Vector.Base.reveal v1)
;                             (FStar.Vector.Base.reveal v2)) ==
;                       FStar.Seq.Base.append (FStar.Seq.Properties.tail (FStar.Vector.Base.reveal v1)
;                         )
;                         (FStar.Vector.Base.reveal v2) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tail_append’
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
       (HasType @x0 (Tm_type uu___212))
       (HasType @x1 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x2 (FStar.Vector.Base.len_t Dummy_value))
       (HasType @x3 (Tm_refine_1fb96cf7e09a4e63c4eb7e6cb2e2de87 uu___212 @x1 @x0))
       (HasType @x4 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7 uu___212 @x1 @x2 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Vector.Properties.fst(97,4-97,49); use=FStar.Vector.Properties.fst(97,4-97,49)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
          (and
           ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(96,13-96,43)
           (or
            label_1
            ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(97,4-97,49)
            (Valid
             ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(97,4-97,49)
             (FStar.UInt.size
              (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
              (BoxInt 32))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (FStar.UInt32.t Dummy_value))
               ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(97,4-97,49)
               (= (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2)) (FStar.UInt32.v @x6))
               ;; def=FStar.UInt32.fsti(115,9-115,10); use=FStar.Vector.Properties.fst(97,4-97,49)
               (= (FStar.UInt32.add @x1 @x2) @x6))
              ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
              (and
               ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(96,13-96,43)
               (or
                label_2
                ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                (Valid
                 ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                 (FStar.UInt.size
                  (Prims.op_Subtraction (FStar.UInt32.v (FStar.UInt32.add @x1 @x2)) (BoxInt 1))
                  (BoxInt 32))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (FStar.UInt32.t Dummy_value))
                   ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.Vector.Properties.fst(97,4-97,49)
                   (=
                    (Prims.op_Subtraction (FStar.UInt32.v (FStar.UInt32.add @x1 @x2)) (BoxInt 1))
                    (FStar.UInt32.v @x7))
                   ;; def=FStar.Vector.Base.fsti(78,9-78,10); use=FStar.Vector.Properties.fst(97,4-97,49)
                   (=
                    (FStar.UInt32.sub (FStar.UInt32.add @x1 @x2) (FStar.UInt32.uint_to_t (BoxInt 1)))
                    @x7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Tm_type uu___212))
                      ;; def=Prims.fst(160,31-160,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                      (=
                       (FStar.Vector.Base.raw
                        uu___212
                        @x0
                        (FStar.UInt32.sub
                         (FStar.UInt32.add @x1 @x2)
                         (FStar.UInt32.uint_to_t (BoxInt 1))))
                       @x8))
                     ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
                     (and
                      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(96,13-96,43)
                      (or
                       label_3
                       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                       (Valid
                        ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                        (FStar.UInt.size
                         (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                         (BoxInt 32))))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (FStar.UInt32.t Dummy_value))
                          ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.Vector.Properties.fst(97,4-97,49)
                          (=
                           (Prims.op_Addition (FStar.UInt32.v @x1) (FStar.UInt32.v @x2))
                           (FStar.UInt32.v @x9))
                          ;; def=FStar.Vector.Properties.fst(75,19-75,39); use=FStar.Vector.Properties.fst(97,4-97,49)
                          (= (FStar.UInt32.add @x1 @x2) @x9))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(97,4-97,49)
                         (and
                          ;; def=FStar.Vector.Properties.fst(75,29-75,37); use=FStar.Vector.Properties.fst(96,22-96,24)
                          (or
                           label_4
                           ;; def=FStar.Vector.Properties.fst(75,29-75,37); use=FStar.Vector.Properties.fst(97,4-97,49)
                           (not (= (FStar.UInt32.add @x1 @x2) (FStar.UInt32.uint_to_t (BoxInt 0)))))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Properties.fst(97,4-97,49)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 Tm_refine_f8aea2ec0a1d5f73bc72e2656b66089b)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Properties.fst(97,4-97,49)
                              (= @x10 (FStar.UInt32.add @x1 @x2))
                              ;; def=FStar.Vector.Properties.fst(75,21-75,22); use=FStar.Vector.Properties.fst(97,4-97,49)
                              (= (FStar.UInt32.add @x1 @x2) @x10))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x11
                                  (FStar.Vector.Base.raw
                                   uu___212
                                   @x0
                                   (FStar.UInt32.sub
                                    (FStar.UInt32.add @x1 @x2)
                                    (FStar.UInt32.uint_to_t (BoxInt 1)))))
                                 ;; def=Prims.fst(160,41-160,42); use=FStar.Vector.Properties.fst(97,4-97,49)
                                 (=
                                  (FStar.Vector.Properties.tail
                                   uu___212
                                   @x0
                                   (FStar.UInt32.add @x1 @x2)
                                   (FStar.Vector.Base.append uu___212 @x0 @x1 @x2 @x3 @x4))
                                  @x11))
                                ;; def=Prims.fst(409,29-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
                                (and
                                 ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(96,13-96,43)
                                 (or
                                  label_5
                                  ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                                  (Valid
                                   ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.Vector.Properties.fst(97,4-97,49)
                                   (FStar.UInt.size
                                    (Prims.op_Subtraction (FStar.UInt32.v @x1) (BoxInt 1))
                                    (BoxInt 32))))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 (FStar.Vector.Base.len_t Dummy_value))
                                     ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.Vector.Properties.fst(97,4-97,49)
                                     (=
                                      (Prims.op_Subtraction (FStar.UInt32.v @x1) (BoxInt 1))
                                      (FStar.UInt32.v @x12))
                                     ;; def=FStar.Vector.Base.fsti(188,20-188,22); use=FStar.Vector.Properties.fst(97,4-97,49)
                                     (=
                                      (FStar.UInt32.sub @x1 (FStar.UInt32.uint_to_t (BoxInt 1)))
                                      @x12))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(97,4-97,49)
                                    (and
                                     ;; def=FStar.Vector.Properties.fst(75,29-75,37); use=FStar.Vector.Properties.fst(93,14-93,16)
                                     (or
                                      label_6
                                      ;; def=FStar.Vector.Properties.fst(75,29-75,37); use=FStar.Vector.Properties.fst(97,4-97,49)
                                      (not (= @x1 (FStar.UInt32.uint_to_t (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 (FStar.Vector.Base.len_t Dummy_value))
                                         ;; def=FStar.Vector.Properties.fst(75,21-91,8); use=FStar.Vector.Properties.fst(97,4-97,49)
                                         (= @x1 @x13))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x14
                                             (FStar.Vector.Base.raw
                                              uu___212
                                              @x0
                                              (FStar.UInt32.sub
                                               @x1
                                               (FStar.UInt32.uint_to_t (BoxInt 1)))))
                                            ;; def=FStar.Vector.Base.fsti(183,5-183,7); use=FStar.Vector.Properties.fst(97,4-97,49)
                                            (=
                                             (FStar.Vector.Properties.tail uu___212 @x0 @x1 @x3)
                                             @x14))
                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(97,4-97,49)
                                           (and
                                            (implies
                                             ;; def=FStar.Vector.Properties.fst(46,4-46,42); use=FStar.Vector.Properties.fst(97,4-97,49)
                                             (Valid
                                              ;; def=FStar.Vector.Properties.fst(46,4-46,42); use=FStar.Vector.Properties.fst(97,4-97,49)
                                              (FStar.UInt.size
                                               (Prims.op_Addition
                                                (FStar.UInt32.v @x1)
                                                (FStar.UInt32.v @x2))
                                               (BoxInt 32)))
                                             ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Properties.fst(96,40-96,42)
                                             (or
                                              label_7
                                              ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Properties.fst(97,4-97,49)
                                              (Valid
                                               ;; def=FStar.Vector.Base.fsti(184,17-184,50); use=FStar.Vector.Properties.fst(97,4-97,49)
                                               (FStar.UInt.size
                                                (Prims.op_Addition
                                                 (FStar.UInt32.v
                                                  (FStar.UInt32.sub
                                                   @x1
                                                   (FStar.UInt32.uint_to_t (BoxInt 1))))
                                                 (FStar.UInt32.v @x2))
                                                (BoxInt 32)))))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                                            (forall ((@x15 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x15
                                                 (Tm_refine_1d8f84389efd1d7343daec52ee1f4cc7
                                                  uu___212
                                                  @x1
                                                  @x2
                                                  @x0))
                                                ;; def=FStar.Vector.Base.fsti(184,5-184,7); use=FStar.Vector.Properties.fst(97,4-97,49)
                                                (= @x4 @x15))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x16
                                                    (FStar.Vector.Base.raw
                                                     uu___212
                                                     @x0
                                                     (FStar.UInt32.add
                                                      (FStar.UInt32.sub
                                                       @x1
                                                       (FStar.UInt32.uint_to_t (BoxInt 1)))
                                                      @x2)))
                                                   ;; def=FStar.Vector.Properties.fst(76,8-96,42); use=FStar.Vector.Properties.fst(97,4-97,49)
                                                   (=
                                                    (FStar.Vector.Base.append
                                                     uu___212
                                                     @x0
                                                     (FStar.UInt32.sub
                                                      @x1
                                                      (FStar.UInt32.uint_to_t (BoxInt 1)))
                                                     @x2
                                                     (FStar.Vector.Properties.tail
                                                      uu___212
                                                      @x0
                                                      @x1
                                                      @x3)
                                                     @x4)
                                                    @x16))
                                                  ;; def=FStar.Vector.Properties.fst(76,20-76,28); use=FStar.Vector.Properties.fst(96,31-96,42)
                                                  (or
                                                   label_8
                                                   ;; def=FStar.Vector.Properties.fst(76,20-76,28); use=FStar.Vector.Properties.fst(97,4-97,49)
                                                   (=
                                                    (FStar.UInt32.add
                                                     (FStar.UInt32.sub
                                                      @x1
                                                      (FStar.UInt32.uint_to_t (BoxInt 1)))
                                                     @x2)
                                                    (FStar.UInt32.sub
                                                     (FStar.UInt32.add @x1 @x2)
                                                     (FStar.UInt32.uint_to_t (BoxInt 1))))))
                                                 :qid @query.12)))
                                              :qid @query.11))))
                                          :qid @query.10)))
                                       :qid @query.9))))
                                   :qid @query.8))))
                               :qid @query.7)))
                            :qid @query.6))))
                        :qid @query.5))))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,4-97,49)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_9 (HasType @x6 Prims.unit))
               ;; def=FStar.Vector.Properties.fst(96,13-96,43); use=FStar.Vector.Properties.fst(97,4-97,49)
               (or
                label_10
                ;; def=FStar.Vector.Properties.fst(96,13-96,43); use=FStar.Vector.Properties.fst(97,4-97,49)
                (=
                 (FStar.Vector.Properties.tail
                  uu___212
                  @x0
                  (FStar.UInt32.add @x1 @x2)
                  (FStar.Vector.Base.append uu___212 @x0 @x1 @x2 @x3 @x4))
                 (FStar.Vector.Base.append
                  uu___212
                  @x0
                  (FStar.UInt32.sub @x1 (FStar.UInt32.uint_to_t (BoxInt 1)))
                  @x2
                  (FStar.Vector.Properties.tail uu___212 @x0 @x1 @x3)
                  @x4))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,4-97,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,4-97,49)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,4-97,49)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,4-97,49)
                (ApplyTT @x5 @x6)))
             :qid @query.14)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_a628b92a37db5834da3188049f9912fa uu___212 @x0 @x1 @x3))
              ;; def=FStar.Seq.Properties.fsti(47,34-47,57); use=FStar.Vector.Properties.fst(97,8-97,37)
              (= (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3) @x6))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Vector.Properties.fst(97,4-97,49)
             (and
              (implies
               ;; def=FStar.Vector.Base.fsti(93,21-93,46); use=FStar.Vector.Properties.fst(97,26-97,37)
               (=
                (FStar.Seq.Base.length uu___212 @x0 (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3))
                (FStar.Vector.Base.raw_length uu___212 @x0 @x1 @x3))
               ;; def=FStar.Seq.Properties.fsti(47,43-47,56); use=FStar.Vector.Properties.fst(97,26-97,37)
               (or
                label_11
                ;; def=FStar.Seq.Properties.fsti(47,43-47,56); use=FStar.Vector.Properties.fst(97,26-97,37)
                (>
                 (BoxInt_proj_0
                  (FStar.Seq.Base.length
                   uu___212
                   @x0
                   (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3)))
                 (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Vector.Properties.fst(97,4-97,49)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 uu___212 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Vector.Properties.fst(97,4-97,49)
                  (= @x7 (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3))
                  ;; def=FStar.Seq.Properties.fsti(47,34-47,36); use=FStar.Vector.Properties.fst(97,4-97,49)
                  (= (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3) @x7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Vector.Properties.fst(97,4-97,49)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (FStar.Seq.Base.seq uu___212 @x0))
                     ;; def=FStar.Seq.Properties.fsti(47,61-47,63); use=FStar.Vector.Properties.fst(97,4-97,49)
                     (= (FStar.Vector.Base.reveal uu___212 @x0 @x2 @x4) @x8))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Vector.Properties.fst(97,8-97,25)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.Seq.Properties.fsti(48,2-48,46); use=FStar.Vector.Properties.fst(97,8-97,25)
                        (=
                         (FStar.Seq.Properties.tail
                          uu___212
                          @x0
                          (FStar.Seq.Base.append
                           uu___212
                           @x0
                           (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3)
                           (FStar.Vector.Base.reveal uu___212 @x0 @x2 @x4)))
                         (FStar.Seq.Base.append
                          uu___212
                          @x0
                          (FStar.Seq.Properties.tail
                           uu___212
                           @x0
                           (FStar.Vector.Base.reveal uu___212 @x0 @x1 @x3))
                          (FStar.Vector.Base.reveal uu___212 @x0 @x2 @x4))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,8-97,25)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Vector.Properties.fst(97,8-97,25)
                        (ApplyTT @x5 @x9)))
                      :qid @query.18)))
                   :qid @query.17)))
                :qid @query.16))))
            :qid @query.15)))
         :qid @query.13))))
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

; QUERY ID: (FStar.Vector.Properties.tail_append, 1)
; STATUS: unsat
