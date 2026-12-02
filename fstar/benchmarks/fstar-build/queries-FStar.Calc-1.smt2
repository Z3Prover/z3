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

; Constructor
(declare-fun FStar.Calc.CalcRefl (Universe Term Term) Term)
; Projector
(declare-fun FStar.Calc.CalcRefl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Calc.CalcRefl_@a (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcRefl_@x (Term) Term)
; Constructor
(declare-fun FStar.Calc.CalcStep (Universe Term Term Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@0 (Term) Universe)
; Projector
(declare-fun FStar.Calc.CalcStep_@_5 (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@_6 (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@a (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@p (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@rs (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@x (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@y (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@z (Term) Term)
; Constructor
(declare-fun FStar.Calc.calc_chain (Universe Term Term Term Term) Term)
; token
(declare-fun FStar.Calc.calc_chain@tok (Universe) Term)
(declare-fun FStar.Calc.uu___is_CalcRefl (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_83892453c3f90a59e2f4fc85193d7de9 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Calc.CalcRefl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Calc.CalcRefl
    (FStar.Calc.CalcRefl_@0 __@x0)
    (FStar.Calc.CalcRefl_@a __@x0)
    (FStar.Calc.CalcRefl_@x __@x0)))))
; Discriminator definition
(define-fun is-FStar.Calc.CalcStep ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 127)
  (=
   __@x0
   (FStar.Calc.CalcStep
    (FStar.Calc.CalcStep_@0 __@x0)
    (FStar.Calc.CalcStep_@a __@x0)
    (FStar.Calc.CalcStep_@rs __@x0)
    (FStar.Calc.CalcStep_@p __@x0)
    (FStar.Calc.CalcStep_@x __@x0)
    (FStar.Calc.CalcStep_@y __@x0)
    (FStar.Calc.CalcStep_@z __@x0)
    (FStar.Calc.CalcStep_@_5 __@x0)
    (FStar.Calc.CalcStep_@_6 __@x0)))))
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
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 119 (Term_constr_id (FStar.Calc.CalcRefl @u0 @x1 @x2)))
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Calc.CalcRefl))
  :named constructor_distinct_FStar.Calc.CalcRefl))
; Constructor distinct
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 127 (Term_constr_id (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Calc.CalcStep))
  :named constructor_distinct_FStar.Calc.CalcStep))
; Constructor distinct
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 112 (Term_constr_id (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Calc.calc_chain))
  :named constructor_distinct_FStar.Calc.calc_chain))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcRefl @u1 @x2 @x3)
      (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7))
     (and
      (= @x3 @x7)
      (= @x3 @x6)
      (= (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x4)) @x5)
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcRefl @u1 @x2 @x3)
       (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7)))
    :qid data_elim_FStar.Calc.CalcRefl))
  :named data_elim_FStar.Calc.CalcRefl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13))
     (and
      (= @x7 @x13)
      (= @x5 @x12)
      (= (Prims.Cons @u1 (FStar.Preorder.relation @u1 @x10) @x4 @x3) @x11)
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Prims.list @u1 (FStar.Preorder.relation @u1 @x10)))
      (HasTypeFuel @u0 @x4 (FStar.Preorder.relation @u1 @x10))
      (HasTypeFuel @u0 @x5 @x10)
      (HasTypeFuel @u0 @x6 @x10)
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 (FStar.Calc.calc_chain @u1 @x10 @x3 @x5 @x6))
      (HasTypeFuel @u0 @x9 (Prims.squash (ApplyTT (ApplyTT @x4 @x6) @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13)))
    :qid data_elim_FStar.Calc.CalcStep))
  :named data_elim_FStar.Calc.CalcStep))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (= (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2)) @x4)
      (= @x3 @x5)
      (= @x3 @x6))
     (HasTypeFuel @u0 (FStar.Calc.CalcRefl @u1 @x2 @x3) (FStar.Calc.calc_chain @u1 @x2 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Calc.CalcRefl @u1 @x2 @x3) (FStar.Calc.calc_chain @u1 @x2 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Calc.CalcRefl@tok))
  :named data_typing_intro_FStar.Calc.CalcRefl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Prims.list @u1 (FStar.Preorder.relation @u1 @x2)))
      (HasTypeFuel @u0 @x4 (FStar.Preorder.relation @u1 @x2))
      (HasTypeFuel @u0 @x5 @x2)
      (HasTypeFuel @u0 @x6 @x2)
      (HasTypeFuel @u0 @x7 @x2)
      (HasTypeFuel @u0 @x8 (FStar.Calc.calc_chain @u1 @x2 @x3 @x5 @x6))
      (HasTypeFuel @u0 @x9 (Prims.squash (ApplyTT (ApplyTT @x4 @x6) @x7)))
      (= (Prims.Cons @u1 (FStar.Preorder.relation @u1 @x2) @x4 @x3) @x10)
      (= @x5 @x11)
      (= @x7 @x12))
     (HasTypeFuel
      @u0
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x2 @x10 @x11 @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x2 @x10 @x11 @x12)))
    :qid data_typing_intro_FStar.Calc.CalcStep@tok))
  :named data_typing_intro_FStar.Calc.CalcStep@tok))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Calc.uu___is_CalcRefl; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Calc.uu___is_CalcRefl @u0 @x1 @x2 @x3 @x4 @x5)
     (BoxBool (is-FStar.Calc.CalcRefl @x5)))
    :pattern ((FStar.Calc.uu___is_CalcRefl @u0 @x1 @x2 @x3 @x4 @x5))
    :qid disc_equation_FStar.Calc.CalcRefl))
  :named disc_equation_FStar.Calc.CalcRefl))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; fresh token
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! (forall ((@u0 Universe))
   (! (= 113 (Term_constr_id (FStar.Calc.calc_chain@tok @u0)))
    :pattern ((FStar.Calc.calc_chain@tok @u0))
    :qid fresh_token_FStar.Calc.calc_chain@tok))
  :named fresh_token_FStar.Calc.calc_chain@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6))
     (or
      (and
       (is-FStar.Calc.CalcRefl @x1)
       (= @u2 (FStar.Calc.CalcRefl_@0 @x1))
       (= @x3 (FStar.Calc.CalcRefl_@a @x1))
       (=
        @x4
        (Prims.Nil (U_unif 4) (FStar.Preorder.relation (U_unif 4) (FStar.Calc.CalcRefl_@a @x1))))
       (= @x5 (FStar.Calc.CalcRefl_@x @x1))
       (= @x6 (FStar.Calc.CalcRefl_@x @x1)))
      (and
       (is-FStar.Calc.CalcStep @x1)
       (= @u2 (FStar.Calc.CalcStep_@0 @x1))
       (= @x3 (FStar.Calc.CalcStep_@a @x1))
       (=
        @x4
        (Prims.Cons
         (U_unif 7)
         (FStar.Preorder.relation (U_unif 7) (FStar.Calc.CalcStep_@a @x1))
         (FStar.Calc.CalcStep_@p @x1)
         (FStar.Calc.CalcStep_@rs @x1)))
       (= @x5 (FStar.Calc.CalcStep_@x @x1))
       (= @x6 (FStar.Calc.CalcStep_@z @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6)))
    :qid fuel_guarded_inversion_FStar.Calc.calc_chain))
  :named fuel_guarded_inversion_FStar.Calc.calc_chain))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
; haseq for Tm_refine_83892453c3f90a59e2f4fc85193d7de9
;;; Fact-ids: Name FStar.Calc.__proj__CalcRefl__item__x; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_83892453c3f90a59e2f4fc85193d7de9))
  :named haseqTm_refine_83892453c3f90a59e2f4fc85193d7de9))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! (and
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Calc.calc_chain@tok @u0))
     :pattern ((FStar.Calc.calc_chain@tok @u0))
     :qid kinding_FStar.Calc.calc_chain@tok))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1))
     :qid kinding_FStar.Calc.calc_chain@tok.1))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2))
     :qid kinding_FStar.Calc.calc_chain@tok.2))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3))
     :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3))
     :qid kinding_FStar.Calc.calc_chain@tok.3))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x1 (Tm_type @u0))
       (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
       (HasType @x3 @x1)
       (HasType @x4 @x1))
      (HasType (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
     :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
     :qid kinding_FStar.Calc.calc_chain@tok.4)))
  :named kinding_FStar.Calc.calc_chain@tok))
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
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@0 (FStar.Calc.CalcRefl @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@0))
  :named projection_inverse_FStar.Calc.CalcRefl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@a (FStar.Calc.CalcRefl @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@a))
  :named projection_inverse_FStar.Calc.CalcRefl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@x (FStar.Calc.CalcRefl @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@x))
  :named projection_inverse_FStar.Calc.CalcRefl_@x))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@0 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @u0)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@0))
  :named projection_inverse_FStar.Calc.CalcStep_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@_5 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x7)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@_5))
  :named projection_inverse_FStar.Calc.CalcStep_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@_6 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x8)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@_6))
  :named projection_inverse_FStar.Calc.CalcStep_@_6))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@a (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x1)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@a))
  :named projection_inverse_FStar.Calc.CalcStep_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@p (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x3)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@p))
  :named projection_inverse_FStar.Calc.CalcStep_@p))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@rs (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x2)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@rs))
  :named projection_inverse_FStar.Calc.CalcStep_@rs))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@x (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x4)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@x))
  :named projection_inverse_FStar.Calc.CalcStep_@x))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@y (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x5)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@y))
  :named projection_inverse_FStar.Calc.CalcStep_@y))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= (FStar.Calc.CalcStep_@z (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x6)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@z))
  :named projection_inverse_FStar.Calc.CalcStep_@z))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Calc.__proj__CalcRefl__item__x; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
      (BoxBool_proj_0 (FStar.Calc.uu___is_CalcRefl @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_83892453c3f90a59e2f4fc85193d7de9))
  :named refinement_interpretation_Tm_refine_83892453c3f90a59e2f4fc85193d7de9))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name FStar.Calc.__proj__CalcRefl__item__x; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_83892453c3f90a59e2f4fc85193d7de9))
  :named refinement_kinding_Tm_refine_83892453c3f90a59e2f4fc85193d7de9))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcRefl @u1 @x2 @x3)
      (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7))
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Calc.CalcRefl @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcRefl @u1 @x2 @x3)
       (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7)))
    :qid subterm_ordering_FStar.Calc.CalcRefl))
  :named subterm_ordering_FStar.Calc.CalcRefl))
; subterm ordering
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13)))
    :qid subterm_ordering_FStar.Calc.CalcStep))
  :named subterm_ordering_FStar.Calc.CalcStep))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3) @x4)
     (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Calc.calc_chain@tok))
  :named token_correspondence_FStar.Calc.calc_chain@tok))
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
;;; Fact-ids: Name FStar.Calc.uu___is_CalcRefl; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.Calc.uu___is_CalcRefl @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.Calc.uu___is_CalcRefl @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Calc.uu___is_CalcRefl))
  :named typing_FStar.Calc.uu___is_CalcRefl))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcRefl? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcRefl? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcRefl__item__x’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_83892453c3f90a59e2f4fc85193d7de9 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(27,16-27,17)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,16-27,17)
          (not
           ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,16-27,17)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcRefl uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcRefl__item__x, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Calc.uu___is_CalcStep (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_19c2f7398de44eeae069cdc596e90099 (Universe Term Term Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Calc.uu___is_CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Calc.uu___is_CalcStep @u0 @x1 @x2 @x3 @x4 @x5)
     (BoxBool (is-FStar.Calc.CalcStep @x5)))
    :pattern ((FStar.Calc.uu___is_CalcStep @u0 @x1 @x2 @x3 @x4 @x5))
    :qid disc_equation_FStar.Calc.CalcStep))
  :named disc_equation_FStar.Calc.CalcStep))
; haseq for Tm_refine_19c2f7398de44eeae069cdc596e90099
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__rs; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_19c2f7398de44eeae069cdc596e90099))
  :named haseqTm_refine_19c2f7398de44eeae069cdc596e90099))
; refinement_interpretation
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__rs; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6))
      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
      (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep @u2 @x3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_19c2f7398de44eeae069cdc596e90099))
  :named refinement_interpretation_Tm_refine_19c2f7398de44eeae069cdc596e90099))
; refinement kinding
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__rs; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_19c2f7398de44eeae069cdc596e90099))
  :named refinement_kinding_Tm_refine_19c2f7398de44eeae069cdc596e90099))
; free var typing
;;; Fact-ids: Name FStar.Calc.uu___is_CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.Calc.uu___is_CalcStep @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.Calc.uu___is_CalcStep @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Calc.uu___is_CalcStep))
  :named typing_FStar.Calc.uu___is_CalcStep))
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcStep? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item__rs’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(29,4-29,6)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(29,4-29,6)
          (not
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(29,4-29,6)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item__rs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcStep? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item__p’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(29,31-29,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(29,31-29,32)
          (not
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(29,31-29,32)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item__p, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcStep? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item__x’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(30,5-30,6)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,5-30,6)
          (not
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,5-30,6)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item__x, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcStep? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item__y’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(30,13-30,14)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,13-30,14)
          (not
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,13-30,14)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item__y, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool). ~(CalcStep? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item__z’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(30,21-30,22)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Prims.bool)
          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,21-30,22)
          (not
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(30,21-30,22)
           (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4))))
         label_1)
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item__z, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Calc.__proj__CalcStep__item__rs (Universe Term Term Term Term Term) Term)
(declare-fun FStar.Calc.__proj__CalcStep__item__x (Universe Term Term Term Term Term) Term)
; Projector equation
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__rs; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(29,4-29,6); use=FStar.Calc.fst(29,4-29,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Calc.__proj__CalcStep__item__rs @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.Calc.CalcStep_@rs @x5))
    :pattern ((FStar.Calc.__proj__CalcStep__item__rs @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.Calc.CalcStep_@rs))
  :named proj_equation_FStar.Calc.CalcStep_@rs))
; Projector equation
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__x; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(30,5-30,6); use=FStar.Calc.fst(30,5-30,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Calc.__proj__CalcStep__item__x @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Calc.CalcStep_@x @x5))
    :pattern ((FStar.Calc.__proj__CalcStep__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.Calc.CalcStep_@x))
  :named proj_equation_FStar.Calc.CalcStep_@x))
; free var typing
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__rs; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(29,4-29,6); use=FStar.Calc.fst(29,4-29,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4)))
     (HasType
      (FStar.Calc.__proj__CalcStep__item__rs @u0 @x1 @x2 @x3 @x4 @x5)
      (Prims.list @u0 (FStar.Preorder.relation @u0 @x1))))
    :pattern ((FStar.Calc.__proj__CalcStep__item__rs @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Calc.__proj__CalcStep__item__rs))
  :named typing_FStar.Calc.__proj__CalcStep__item__rs))
; free var typing
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__x; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(30,5-30,6); use=FStar.Calc.fst(30,5-30,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.Calc.__proj__CalcStep__item__x @u0 @x1 @x2 @x3 @x4 @x5) @x1))
    :pattern ((FStar.Calc.__proj__CalcStep__item__x @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Calc.__proj__CalcStep__item__x))
  :named typing_FStar.Calc.__proj__CalcStep__item__x))
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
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



; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool).
;     (~(CalcStep? projectee) ==> Prims.l_False) /\
;     (forall (b: Prims.list (FStar.Preorder.relation a))
;         (b: FStar.Preorder.relation a)
;         (b: a)
;         (b: a)
;         (b: a)
;         (b: FStar.Calc.calc_chain b b b)
;         (b: Prims.squash (b b b)).
;         projectee == FStar.Calc.CalcStep b b b ==>
;         (forall (b: Prims.squash (b b b)) (any_result: FStar.Calc.calc_chain (b :: b) b b).
;             FStar.Calc.CalcStep b b b == any_result ==>
;             b :: b == _ /\ (b == _) /\ (b == _) /\ CalcStep? (FStar.Calc.CalcStep b b b) /\
;             (forall (return_val: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;                 return_val == FStar.Calc.CalcStep b b b ==>
;                 FStar.Calc.CalcStep b b b == return_val ==>
;                 (forall (any_result: Prims.list (FStar.Preorder.relation a)).
;                     (FStar.Calc.CalcStep b b b).rs == any_result ==>
;                     (forall (b: Prims.squash (b b b))
;                         (any_result: FStar.Calc.calc_chain (b :: b) b b).
;                         FStar.Calc.CalcStep b b b == any_result ==>
;                         b :: b == _ /\ (b == _) /\ (b == _) /\ CalcStep? (FStar.Calc.CalcStep b b b) /\
;                         (forall (return_val: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;                             return_val == FStar.Calc.CalcStep b b b ==>
;                             FStar.Calc.CalcStep b b b == return_val ==>
;                             (forall (any_result: a).
;                                 (FStar.Calc.CalcStep b b b).x == any_result ==>
;                                 (forall (b: Prims.squash (b b b))
;                                     (any_result: FStar.Calc.calc_chain (b :: b) b b).
;                                     FStar.Calc.CalcStep b b b == any_result ==>
;                                     b :: b == _ /\ (b == _) /\ (b == _) /\
;                                     CalcStep? (FStar.Calc.CalcStep b b b)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item___5’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.bool)
         ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
         (and
          (implies
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
           (not
            ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
            (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4)))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (FStar.Preorder.relation uu___110 @x0))
                ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 @x0)
                      ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                      (forall ((@x10 Term))
                       (! (implies
                         (HasType @x10 @x0)
                         ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                         (forall ((@x11 Term))
                          (! (implies
                            (HasType @x11 (FStar.Calc.calc_chain uu___110 @x0 @x6 @x8 @x9))
                            ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                (=
                                 @x4
                                 (FStar.Calc.CalcStep uu___110 @x0 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
                               ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                               (forall ((@x13 Term))
                                (! (implies
                                  (HasType @x13 (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x14
                                       (FStar.Calc.calc_chain
                                        uu___110
                                        @x0
                                        (Prims.Cons
                                         uu___110
                                         (FStar.Preorder.relation uu___110 @x0)
                                         @x7
                                         @x6)
                                        @x8
                                        @x10))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-29,6)
                                      (=
                                       (FStar.Calc.CalcStep
                                        uu___110
                                        @x0
                                        @x6
                                        @x7
                                        @x8
                                        @x9
                                        @x10
                                        @x11
                                        @x12)
                                       @x14))
                                     ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                     (and
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_2
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (=
                                        (Prims.Cons
                                         uu___110
                                         (FStar.Preorder.relation uu___110 @x0)
                                         @x7
                                         @x6)
                                        @x1))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_3
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (= @x8 @x2))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_4
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (= @x10 @x3))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_5
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (BoxBool_proj_0
                                        (FStar.Calc.uu___is_CalcStep
                                         uu___110
                                         @x0
                                         @x1
                                         @x2
                                         @x3
                                         (FStar.Calc.CalcStep
                                          uu___110
                                          @x0
                                          @x6
                                          @x7
                                          @x8
                                          @x9
                                          @x10
                                          @x11
                                          @x12))))
                                      ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x15
                                           (Tm_refine_19c2f7398de44eeae069cdc596e90099
                                            uu___110
                                            @x0
                                            @x1
                                            @x2
                                            @x3))
                                          ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                          (=
                                           @x15
                                           (FStar.Calc.CalcStep
                                            uu___110
                                            @x0
                                            @x6
                                            @x7
                                            @x8
                                            @x9
                                            @x10
                                            @x11
                                            @x12))
                                          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                          (=
                                           (FStar.Calc.CalcStep
                                            uu___110
                                            @x0
                                            @x6
                                            @x7
                                            @x8
                                            @x9
                                            @x10
                                            @x11
                                            @x12)
                                           @x15))
                                         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x16
                                              (Prims.list
                                               uu___110
                                               (FStar.Preorder.relation uu___110 @x0)))
                                             (=
                                              (FStar.Calc.__proj__CalcStep__item__rs
                                               uu___110
                                               @x0
                                               @x1
                                               @x2
                                               @x3
                                               (FStar.Calc.CalcStep
                                                uu___110
                                                @x0
                                                @x6
                                                @x7
                                                @x8
                                                @x9
                                                @x10
                                                @x11
                                                @x12))
                                              @x16))
                                            ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (HasType
                                                @x17
                                                (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                               ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x18
                                                    (FStar.Calc.calc_chain
                                                     uu___110
                                                     @x0
                                                     (Prims.Cons
                                                      uu___110
                                                      (FStar.Preorder.relation uu___110 @x0)
                                                      @x7
                                                      @x6)
                                                     @x8
                                                     @x10))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-30,6)
                                                   (=
                                                    (FStar.Calc.CalcStep
                                                     uu___110
                                                     @x0
                                                     @x6
                                                     @x7
                                                     @x8
                                                     @x9
                                                     @x10
                                                     @x11
                                                     @x12)
                                                    @x18))
                                                  ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                                  (and
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_6
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (=
                                                     (Prims.Cons
                                                      uu___110
                                                      (FStar.Preorder.relation uu___110 @x0)
                                                      @x7
                                                      @x6)
                                                     @x1))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_7
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (= @x8 @x2))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_8
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (= @x10 @x3))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_9
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (BoxBool_proj_0
                                                     (FStar.Calc.uu___is_CalcStep
                                                      uu___110
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3
                                                      (FStar.Calc.CalcStep
                                                       uu___110
                                                       @x0
                                                       @x6
                                                       @x7
                                                       @x8
                                                       @x9
                                                       @x10
                                                       @x11
                                                       @x12))))
                                                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x19
                                                        (Tm_refine_19c2f7398de44eeae069cdc596e90099
                                                         uu___110
                                                         @x0
                                                         @x1
                                                         @x2
                                                         @x3))
                                                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                       (=
                                                        @x19
                                                        (FStar.Calc.CalcStep
                                                         uu___110
                                                         @x0
                                                         @x6
                                                         @x7
                                                         @x8
                                                         @x9
                                                         @x10
                                                         @x11
                                                         @x12))
                                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                       (=
                                                        (FStar.Calc.CalcStep
                                                         uu___110
                                                         @x0
                                                         @x6
                                                         @x7
                                                         @x8
                                                         @x9
                                                         @x10
                                                         @x11
                                                         @x12)
                                                        @x19))
                                                      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
                                                      (forall ((@x20 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x20 @x0)
                                                          (=
                                                           (FStar.Calc.__proj__CalcStep__item__x
                                                            uu___110
                                                            @x0
                                                            @x1
                                                            @x2
                                                            @x3
                                                            (FStar.Calc.CalcStep
                                                             uu___110
                                                             @x0
                                                             @x6
                                                             @x7
                                                             @x8
                                                             @x9
                                                             @x10
                                                             @x11
                                                             @x12))
                                                           @x20))
                                                         ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                                                         (forall ((@x21 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x21
                                                             (Prims.squash
                                                              (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                                            (forall ((@x22 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x22
                                                                 (FStar.Calc.calc_chain
                                                                  uu___110
                                                                  @x0
                                                                  (Prims.Cons
                                                                   uu___110
                                                                   (FStar.Preorder.relation
                                                                    uu___110
                                                                    @x0)
                                                                   @x7
                                                                   @x6)
                                                                  @x8
                                                                  @x10))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-30,14)
                                                                (=
                                                                 (FStar.Calc.CalcStep
                                                                  uu___110
                                                                  @x0
                                                                  @x6
                                                                  @x7
                                                                  @x8
                                                                  @x9
                                                                  @x10
                                                                  @x11
                                                                  @x12)
                                                                 @x22))
                                                               ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                               (and
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_10
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (=
                                                                  (Prims.Cons
                                                                   uu___110
                                                                   (FStar.Preorder.relation
                                                                    uu___110
                                                                    @x0)
                                                                   @x7
                                                                   @x6)
                                                                  @x1))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_11
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (= @x8 @x2))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_12
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (= @x10 @x3))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_13
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (BoxBool_proj_0
                                                                  (FStar.Calc.uu___is_CalcStep
                                                                   uu___110
                                                                   @x0
                                                                   @x1
                                                                   @x2
                                                                   @x3
                                                                   (FStar.Calc.CalcStep
                                                                    uu___110
                                                                    @x0
                                                                    @x6
                                                                    @x7
                                                                    @x8
                                                                    @x9
                                                                    @x10
                                                                    @x11
                                                                    @x12))))))
                                                              :qid @query.18)))
                                                           :qid @query.17)))
                                                        :qid @query.16)))
                                                     :qid @query.15))))
                                                 :qid @query.14)))
                                              :qid @query.13)))
                                           :qid @query.12)))
                                        :qid @query.11))))
                                    :qid @query.10)))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item___5, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Calc.__proj__CalcStep__item__y (Universe Term Term Term Term Term) Term)
; Projector equation
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__y; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(30,13-30,14); use=FStar.Calc.fst(30,13-30,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Calc.__proj__CalcStep__item__y @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Calc.CalcStep_@y @x5))
    :pattern ((FStar.Calc.__proj__CalcStep__item__y @u0 @x1 @x2 @x3 @x4 @x5))
    :qid proj_equation_FStar.Calc.CalcStep_@y))
  :named proj_equation_FStar.Calc.CalcStep_@y))
; free var typing
;;; Fact-ids: Name FStar.Calc.__proj__CalcStep__item__y; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(30,13-30,14); use=FStar.Calc.fst(30,13-30,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_19c2f7398de44eeae069cdc596e90099 @u0 @x1 @x2 @x3 @x4)))
     (HasType (FStar.Calc.__proj__CalcStep__item__y @u0 @x1 @x2 @x3 @x4 @x5) @x1))
    :pattern ((FStar.Calc.__proj__CalcStep__item__y @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Calc.__proj__CalcStep__item__y))
  :named typing_FStar.Calc.__proj__CalcStep__item__y))
(push) ;; push{1
; universe local constant
(declare-fun uu___110 () Universe)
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



; Encoding query formula : forall (a: Type)
;   (_: Prims.list (FStar.Preorder.relation a))
;   (_: a)
;   (_: a)
;   (projectee: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;   (* - Could not prove post-condition *)
;   forall (any_result: Prims.bool).
;     (~(CalcStep? projectee) ==> Prims.l_False) /\
;     (forall (b: Prims.list (FStar.Preorder.relation a))
;         (b: FStar.Preorder.relation a)
;         (b: a)
;         (b: a)
;         (b: a)
;         (b: FStar.Calc.calc_chain b b b)
;         (b: Prims.squash (b b b)).
;         projectee == FStar.Calc.CalcStep b b b ==>
;         (forall (b: Prims.squash (b b b)) (any_result: FStar.Calc.calc_chain (b :: b) b b).
;             FStar.Calc.CalcStep b b b == any_result ==>
;             b :: b == _ /\ (b == _) /\ (b == _) /\ CalcStep? (FStar.Calc.CalcStep b b b) /\
;             (forall (return_val: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;                 return_val == FStar.Calc.CalcStep b b b ==>
;                 FStar.Calc.CalcStep b b b == return_val ==>
;                 (forall (any_result: FStar.Preorder.relation a)
;                     (b: Prims.squash (b b b))
;                     (any_result: FStar.Calc.calc_chain (b :: b) b b).
;                     FStar.Calc.CalcStep b b b == any_result ==>
;                     b :: b == _ /\ (b == _) /\ (b == _) /\ CalcStep? (FStar.Calc.CalcStep b b b) /\
;                     (forall (return_val: _: FStar.Calc.calc_chain _ _ _ {CalcStep? _}).
;                         return_val == FStar.Calc.CalcStep b b b ==>
;                         FStar.Calc.CalcStep b b b == return_val ==>
;                         (forall (any_result: a).
;                             (FStar.Calc.CalcStep b b b).y == any_result ==>
;                             (forall (b: Prims.squash (b b b))
;                                 (any_result: FStar.Calc.calc_chain (b :: b) b b).
;                                 FStar.Calc.CalcStep b b b == any_result ==>
;                                 b :: b == _ /\ (b == _) /\ (b == _) /\
;                                 CalcStep? (FStar.Calc.CalcStep b b b))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CalcStep__item___6’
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
       (HasType @x0 (Tm_type uu___110))
       (HasType @x1 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_19c2f7398de44eeae069cdc596e90099 uu___110 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.bool)
         ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
         (and
          (implies
           ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
           (not
            ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
            (BoxBool_proj_0 (FStar.Calc.uu___is_CalcStep uu___110 @x0 @x1 @x2 @x3 @x4)))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Prims.list uu___110 (FStar.Preorder.relation uu___110 @x0)))
             ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (FStar.Preorder.relation uu___110 @x0))
                ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 @x0)
                   ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 @x0)
                      ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                      (forall ((@x10 Term))
                       (! (implies
                         (HasType @x10 @x0)
                         ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                         (forall ((@x11 Term))
                          (! (implies
                            (HasType @x11 (FStar.Calc.calc_chain uu___110 @x0 @x6 @x8 @x9))
                            ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                (=
                                 @x4
                                 (FStar.Calc.CalcStep uu___110 @x0 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
                               ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                               (forall ((@x13 Term))
                                (! (implies
                                  (HasType @x13 (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x14
                                       (FStar.Calc.calc_chain
                                        uu___110
                                        @x0
                                        (Prims.Cons
                                         uu___110
                                         (FStar.Preorder.relation uu___110 @x0)
                                         @x7
                                         @x6)
                                        @x8
                                        @x10))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-29,32)
                                      (=
                                       (FStar.Calc.CalcStep
                                        uu___110
                                        @x0
                                        @x6
                                        @x7
                                        @x8
                                        @x9
                                        @x10
                                        @x11
                                        @x12)
                                       @x14))
                                     ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                     (and
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_2
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (=
                                        (Prims.Cons
                                         uu___110
                                         (FStar.Preorder.relation uu___110 @x0)
                                         @x7
                                         @x6)
                                        @x1))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_3
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (= @x8 @x2))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_4
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (= @x10 @x3))
                                      ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                      (or
                                       label_5
                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                       (BoxBool_proj_0
                                        (FStar.Calc.uu___is_CalcStep
                                         uu___110
                                         @x0
                                         @x1
                                         @x2
                                         @x3
                                         (FStar.Calc.CalcStep
                                          uu___110
                                          @x0
                                          @x6
                                          @x7
                                          @x8
                                          @x9
                                          @x10
                                          @x11
                                          @x12))))
                                      ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x15
                                           (Tm_refine_19c2f7398de44eeae069cdc596e90099
                                            uu___110
                                            @x0
                                            @x1
                                            @x2
                                            @x3))
                                          ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                          (=
                                           @x15
                                           (FStar.Calc.CalcStep
                                            uu___110
                                            @x0
                                            @x6
                                            @x7
                                            @x8
                                            @x9
                                            @x10
                                            @x11
                                            @x12))
                                          ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                          (=
                                           (FStar.Calc.CalcStep
                                            uu___110
                                            @x0
                                            @x6
                                            @x7
                                            @x8
                                            @x9
                                            @x10
                                            @x11
                                            @x12)
                                           @x15))
                                         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (HasType @x16 (FStar.Preorder.relation uu___110 @x0))
                                            ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (HasType
                                                @x17
                                                (Prims.squash (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                               ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x18
                                                    (FStar.Calc.calc_chain
                                                     uu___110
                                                     @x0
                                                     (Prims.Cons
                                                      uu___110
                                                      (FStar.Preorder.relation uu___110 @x0)
                                                      @x7
                                                      @x6)
                                                     @x8
                                                     @x10))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-30,14)
                                                   (=
                                                    (FStar.Calc.CalcStep
                                                     uu___110
                                                     @x0
                                                     @x6
                                                     @x7
                                                     @x8
                                                     @x9
                                                     @x10
                                                     @x11
                                                     @x12)
                                                    @x18))
                                                  ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
                                                  (and
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_6
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (=
                                                     (Prims.Cons
                                                      uu___110
                                                      (FStar.Preorder.relation uu___110 @x0)
                                                      @x7
                                                      @x6)
                                                     @x1))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_7
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (= @x8 @x2))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_8
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (= @x10 @x3))
                                                   ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                   (or
                                                    label_9
                                                    ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                    (BoxBool_proj_0
                                                     (FStar.Calc.uu___is_CalcStep
                                                      uu___110
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3
                                                      (FStar.Calc.CalcStep
                                                       uu___110
                                                       @x0
                                                       @x6
                                                       @x7
                                                       @x8
                                                       @x9
                                                       @x10
                                                       @x11
                                                       @x12))))
                                                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x19
                                                        (Tm_refine_19c2f7398de44eeae069cdc596e90099
                                                         uu___110
                                                         @x0
                                                         @x1
                                                         @x2
                                                         @x3))
                                                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                       (=
                                                        @x19
                                                        (FStar.Calc.CalcStep
                                                         uu___110
                                                         @x0
                                                         @x6
                                                         @x7
                                                         @x8
                                                         @x9
                                                         @x10
                                                         @x11
                                                         @x12))
                                                       ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                       (=
                                                        (FStar.Calc.CalcStep
                                                         uu___110
                                                         @x0
                                                         @x6
                                                         @x7
                                                         @x8
                                                         @x9
                                                         @x10
                                                         @x11
                                                         @x12)
                                                        @x19))
                                                      ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
                                                      (forall ((@x20 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x20 @x0)
                                                          (=
                                                           (FStar.Calc.__proj__CalcStep__item__y
                                                            uu___110
                                                            @x0
                                                            @x1
                                                            @x2
                                                            @x3
                                                            (FStar.Calc.CalcStep
                                                             uu___110
                                                             @x0
                                                             @x6
                                                             @x7
                                                             @x8
                                                             @x9
                                                             @x10
                                                             @x11
                                                             @x12))
                                                           @x20))
                                                         ;; def=Prims.fst(381,28-381,49); use=Prims.fst(399,19-399,33)
                                                         (forall ((@x21 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x21
                                                             (Prims.squash
                                                              (ApplyTT (ApplyTT @x7 @x9) @x10)))
                                                            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                                                            (forall ((@x22 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x22
                                                                 (FStar.Calc.calc_chain
                                                                  uu___110
                                                                  @x0
                                                                  (Prims.Cons
                                                                   uu___110
                                                                   (FStar.Preorder.relation
                                                                    uu___110
                                                                    @x0)
                                                                   @x7
                                                                   @x6)
                                                                  @x8
                                                                  @x10))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-30,22)
                                                                (=
                                                                 (FStar.Calc.CalcStep
                                                                  uu___110
                                                                  @x0
                                                                  @x6
                                                                  @x7
                                                                  @x8
                                                                  @x9
                                                                  @x10
                                                                  @x11
                                                                  @x12)
                                                                 @x22))
                                                               ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                               (and
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_10
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (=
                                                                  (Prims.Cons
                                                                   uu___110
                                                                   (FStar.Preorder.relation
                                                                    uu___110
                                                                    @x0)
                                                                   @x7
                                                                   @x6)
                                                                  @x1))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_11
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (= @x8 @x2))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_12
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (= @x10 @x3))
                                                                ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                (or
                                                                 label_13
                                                                 ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
                                                                 (BoxBool_proj_0
                                                                  (FStar.Calc.uu___is_CalcStep
                                                                   uu___110
                                                                   @x0
                                                                   @x1
                                                                   @x2
                                                                   @x3
                                                                   (FStar.Calc.CalcStep
                                                                    uu___110
                                                                    @x0
                                                                    @x6
                                                                    @x7
                                                                    @x8
                                                                    @x9
                                                                    @x10
                                                                    @x11
                                                                    @x12))))))
                                                              :qid @query.18)))
                                                           :qid @query.17)))
                                                        :qid @query.16)))
                                                     :qid @query.15))))
                                                 :qid @query.14)))
                                              :qid @query.13)))
                                           :qid @query.12)))
                                        :qid @query.11))))
                                    :qid @query.10)))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.Calc.__proj__CalcStep__item___6, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Calc.calc_chain_related (Universe Term Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.Calc.calc_chain_related; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(33,8-33,26); use=FStar.Calc.fsti(33,8-33,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_chain_related @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_chain_related @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_chain_related))
  :named typing_FStar.Calc.calc_chain_related))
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
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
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
(declare-fun uu___586 () Universe)
; a : Type (Type)
(declare-fun x_05d41116fdcc7d95caaf95d3a215bd22_1 () Term)
; binder_x_05d41116fdcc7d95caaf95d3a215bd22_1
;;; Fact-ids: 
(assert
 (! (HasType x_05d41116fdcc7d95caaf95d3a215bd22_1 (Tm_type uu___586))
  :named binder_x_05d41116fdcc7d95caaf95d3a215bd22_1))
; rs : Prims.list (FStar.Preorder.relation a) (Prims.list (FStar.Preorder.relation a))
(declare-fun x_7d21b70faae7b7b1c15ded0363c55a56_2 () Term)
; binder_x_7d21b70faae7b7b1c15ded0363c55a56_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_7d21b70faae7b7b1c15ded0363c55a56_2
   (Prims.list uu___586 (FStar.Preorder.relation uu___586 x_05d41116fdcc7d95caaf95d3a215bd22_1)))
  :named binder_x_7d21b70faae7b7b1c15ded0363c55a56_2))
; x : a (a)
(declare-fun x_66c5c4dfca54c5328906086249ab7785_3 () Term)
; binder_x_66c5c4dfca54c5328906086249ab7785_3
;;; Fact-ids: 
(assert
 (! (HasType x_66c5c4dfca54c5328906086249ab7785_3 x_05d41116fdcc7d95caaf95d3a215bd22_1)
  :named binder_x_66c5c4dfca54c5328906086249ab7785_3))
; y : a (a)
(declare-fun x_66c5c4dfca54c5328906086249ab7785_4 () Term)
; binder_x_66c5c4dfca54c5328906086249ab7785_4
;;; Fact-ids: 
(assert
 (! (HasType x_66c5c4dfca54c5328906086249ab7785_4 x_05d41116fdcc7d95caaf95d3a215bd22_1)
  :named binder_x_66c5c4dfca54c5328906086249ab7785_4))
; pf : FStar.Calc.calc_chain rs x y (FStar.Calc.calc_chain rs x y)
(declare-fun x_97e6bff8dd2b4c4e6f034770e9fdf518_5 () Term)
; binder_x_97e6bff8dd2b4c4e6f034770e9fdf518_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_97e6bff8dd2b4c4e6f034770e9fdf518_5
   (FStar.Calc.calc_chain
    uu___586
    x_05d41116fdcc7d95caaf95d3a215bd22_1
    x_7d21b70faae7b7b1c15ded0363c55a56_2
    x_66c5c4dfca54c5328906086249ab7785_3
    x_66c5c4dfca54c5328906086249ab7785_4))
  :named binder_x_97e6bff8dd2b4c4e6f034770e9fdf518_5))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Calc.elim_calc_chain (Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Calc.elim_calc_chain@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; w: a -> Prims.GTot prop
(declare-fun Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 (Universe) Term)
; kinding_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fst(32,25-32,26); use=FStar.Calc.fst(32,46-32,47)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
  :named kinding_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fst(32,25-32,26); use=FStar.Calc.fst(32,46-32,47)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u2)))
    :qid FStar.Calc_pre_typing_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
  :named FStar.Calc_pre_typing_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
; interpretation_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fst(32,25-32,26); use=FStar.Calc.fst(32,46-32,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u1))
     (and
      ;; def=FStar.Calc.fst(32,25-32,26); use=FStar.Calc.fst(32,46-32,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_05d41116fdcc7d95caaf95d3a215bd22_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Calc_interpretation_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u1)))
    :qid FStar.Calc_interpretation_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
  :named FStar.Calc_interpretation_Tm_arrow_409edb80e37dc66e226a13eb9e856fc9))
(declare-fun Tm_abs_5b3ad7b46307b46f0658207ad683506a (Universe Term) Term)
; typing_Tm_abs_5b3ad7b46307b46f0658207ad683506a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_5b3ad7b46307b46f0658207ad683506a @u0 @x1)
     (Tm_arrow_409edb80e37dc66e226a13eb9e856fc9 @u0))
    :pattern ((Tm_abs_5b3ad7b46307b46f0658207ad683506a @u0 @x1))
    :qid typing_Tm_abs_5b3ad7b46307b46f0658207ad683506a))
  :named typing_Tm_abs_5b3ad7b46307b46f0658207ad683506a))
; interpretation_Tm_abs_5b3ad7b46307b46f0658207ad683506a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5b3ad7b46307b46f0658207ad683506a @u1 @x2) @x0)
     (Prims.l_and
      (FStar.Calc.calc_chain_related
       @u1
       x_05d41116fdcc7d95caaf95d3a215bd22_1
       (Prims.Cons_@tl @x2)
       x_66c5c4dfca54c5328906086249ab7785_3
       @x0)
      (ApplyTT (ApplyTT (Prims.Cons_@hd @x2) @x0) x_66c5c4dfca54c5328906086249ab7785_4)))
    :pattern ((ApplyTT (Tm_abs_5b3ad7b46307b46f0658207ad683506a @u1 @x2) @x0))
    :qid interpretation_Tm_abs_5b3ad7b46307b46f0658207ad683506a))
  :named interpretation_Tm_abs_5b3ad7b46307b46f0658207ad683506a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       @u0
       x_05d41116fdcc7d95caaf95d3a215bd22_1
       (Tm_abs_5b3ad7b46307b46f0658207ad683506a @u0 @x1)))
     ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
     (exists ((@x2 Term))
      (! (and
        (HasType @x2 x_05d41116fdcc7d95caaf95d3a215bd22_1)
        ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
        (Valid
         ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
         (FStar.Calc.calc_chain_related
          @u0
          x_05d41116fdcc7d95caaf95d3a215bd22_1
          (Prims.Cons_@tl @x1)
          x_66c5c4dfca54c5328906086249ab7785_3
          @x2))
        ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
        (Valid
         ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
         (ApplyTT (ApplyTT (Prims.Cons_@hd @x1) @x2) x_66c5c4dfca54c5328906086249ab7785_4)))
       :qid l_quant_interp_2347660dfcf2ff3a4f3eb9f1b7471135.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        @u0
        x_05d41116fdcc7d95caaf95d3a215bd22_1
        (Tm_abs_5b3ad7b46307b46f0658207ad683506a @u0 @x1))))
    :qid l_quant_interp_2347660dfcf2ff3a4f3eb9f1b7471135))
  :named l_quant_interp_2347660dfcf2ff3a4f3eb9f1b7471135))



; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.Calc.calc_chain_related rs x y ==> p pure_result) ==>
;   (forall (b: Prims.prop).
;       (match rs with
;         | [] -> x == y
;         | r1 :: rs -> exists (w: a). FStar.Calc.calc_chain_related rs x w /\ r1 w y) ==
;       b ==>
;       (forall (pure_result: Prims.unit).
;           (match rs with
;             | [] -> x == y
;             | r1 :: rs -> exists (w: a). FStar.Calc.calc_chain_related rs x w /\ r1 w y) ==
;           FStar.Calc.calc_chain_related rs x y ==>
;           (forall (any_result: Prims.bool) (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (~(CalcRefl? pf) /\ ~(CalcStep? pf) ==> Prims.l_False) /\
;               (forall (b: a).
;                   pf == FStar.Calc.CalcRefl ==> (forall (any_result: Prims.unit). k any_result)) /\
;               (~(CalcRefl? pf) ==>
;                 (forall (b: Prims.list (FStar.Preorder.relation a))
;                     (b: FStar.Preorder.relation a)
;                     (b: a)
;                     (b: a)
;                     (b: a)
;                     (b: FStar.Calc.calc_chain b b b)
;                     (b: Prims.squash (b b b)).
;                     pf == FStar.Calc.CalcStep b b b ==>
;                     (b << rs \/ b === rs /\ (b << x \/ b === x /\ (b << y \/ b === y /\ b << pf))) /\
;                     (forall (any_result: FStar.Calc.calc_chain b b b).
;                         b == any_result ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.Calc.calc_chain_related b b b ==> k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec elim_calc_chain’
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
   ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(34,3-39,47)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(34,3-39,47)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(34,3-39,47)
           (or
            label_2
            ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(34,3-39,47)
            (Valid
             ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(34,3-39,47)
             (FStar.Calc.calc_chain_related
              uu___586
              x_05d41116fdcc7d95caaf95d3a215bd22_1
              x_7d21b70faae7b7b1c15ded0363c55a56_2
              x_66c5c4dfca54c5328906086249ab7785_3
              x_66c5c4dfca54c5328906086249ab7785_4))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(34,3-39,47)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(34,3-39,47)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(34,3-39,47)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(34,3-39,47)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.prop)
          ;; def=FStar.Calc.fst(35,8-35,50); use=FStar.Calc.fst(35,8-35,50)
          (=
           (let ((@lb2 x_7d21b70faae7b7b1c15ded0363c55a56_2))
            (ite
             (is-Prims.Nil @lb2)
             (Prims.eq2
              uu___586
              x_05d41116fdcc7d95caaf95d3a215bd22_1
              x_66c5c4dfca54c5328906086249ab7785_3
              x_66c5c4dfca54c5328906086249ab7785_4)
             (ite
              (is-Prims.Cons @lb2)
              (Prims.l_Exists
               uu___586
               x_05d41116fdcc7d95caaf95d3a215bd22_1
               (Tm_abs_5b3ad7b46307b46f0658207ad683506a uu___586 @lb2))
              Tm_unit)))
           @x1))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(36,4-36,13)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Calc.fst(36,4-36,13)
             (=
              (let ((@lb3 x_7d21b70faae7b7b1c15ded0363c55a56_2))
               (ite
                (is-Prims.Nil @lb3)
                (Prims.eq2
                 uu___586
                 x_05d41116fdcc7d95caaf95d3a215bd22_1
                 x_66c5c4dfca54c5328906086249ab7785_3
                 x_66c5c4dfca54c5328906086249ab7785_4)
                (ite
                 (is-Prims.Cons @lb3)
                 (Prims.l_Exists
                  uu___586
                  x_05d41116fdcc7d95caaf95d3a215bd22_1
                  (Tm_abs_5b3ad7b46307b46f0658207ad683506a uu___586 @lb3))
                 Tm_unit)))
              (FStar.Calc.calc_chain_related
               uu___586
               x_05d41116fdcc7d95caaf95d3a215bd22_1
               x_7d21b70faae7b7b1c15ded0363c55a56_2
               x_66c5c4dfca54c5328906086249ab7785_3
               x_66c5c4dfca54c5328906086249ab7785_4)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(34,3-39,47)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 Prims.bool)
               ;; def=Prims.fst(368,4-368,99); use=FStar.Calc.fst(34,3-39,47)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.Calc.fst(34,3-39,47)
                   (forall ((@x5 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.Calc.fst(34,3-39,47)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.Calc.fst(34,3-39,47)
                       (ApplyTT @x0 @x5))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Calc.fst(34,3-39,47)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Calc.fst(34,3-39,47)
                       (ApplyTT @x4 @x5)))
                     :weight 0
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.6)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Calc.fst(34,3-39,47)
                  (and
                   (implies
                    ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                    (and
                     ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                     (not
                      ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                      (BoxBool_proj_0
                       (FStar.Calc.uu___is_CalcRefl
                        uu___586
                        x_05d41116fdcc7d95caaf95d3a215bd22_1
                        x_7d21b70faae7b7b1c15ded0363c55a56_2
                        x_66c5c4dfca54c5328906086249ab7785_3
                        x_66c5c4dfca54c5328906086249ab7785_4
                        x_97e6bff8dd2b4c4e6f034770e9fdf518_5)))
                     ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                     (not
                      ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                      (BoxBool_proj_0
                       (FStar.Calc.uu___is_CalcStep
                        uu___586
                        x_05d41116fdcc7d95caaf95d3a215bd22_1
                        x_7d21b70faae7b7b1c15ded0363c55a56_2
                        x_66c5c4dfca54c5328906086249ab7785_3
                        x_66c5c4dfca54c5328906086249ab7785_4
                        x_97e6bff8dd2b4c4e6f034770e9fdf518_5))))
                    label_3)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 x_05d41116fdcc7d95caaf95d3a215bd22_1)
                       ;; def=FStar.Calc.fst(32,61-38,14); use=FStar.Calc.fst(37,10-38,14)
                       (=
                        x_97e6bff8dd2b4c4e6f034770e9fdf518_5
                        (FStar.Calc.CalcRefl uu___586 x_05d41116fdcc7d95caaf95d3a215bd22_1 @x5)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(34,3-39,47)
                      (forall ((@x6 Term))
                       (! (implies
                         (HasType @x6 Prims.unit)
                         ;; def=Prims.fst(419,90-419,102); use=FStar.Calc.fst(34,3-39,47)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Calc.fst(34,3-39,47)
                          (ApplyTT @x4 @x6)))
                        :qid @query.8)))
                     :qid @query.7))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.Calc.fst(34,3-39,47)
                    (not
                     ;; def=FStar.Calc.fst(32,61-32,63); use=FStar.Calc.fst(37,10-37,12)
                     (BoxBool_proj_0
                      (FStar.Calc.uu___is_CalcRefl
                       uu___586
                       x_05d41116fdcc7d95caaf95d3a215bd22_1
                       x_7d21b70faae7b7b1c15ded0363c55a56_2
                       x_66c5c4dfca54c5328906086249ab7785_3
                       x_66c5c4dfca54c5328906086249ab7785_4
                       x_97e6bff8dd2b4c4e6f034770e9fdf518_5)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType
                        @x5
                        (Prims.list
                         uu___586
                         (FStar.Preorder.relation uu___586 x_05d41116fdcc7d95caaf95d3a215bd22_1)))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType
                           @x6
                           (FStar.Preorder.relation uu___586 x_05d41116fdcc7d95caaf95d3a215bd22_1))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                          (forall ((@x7 Term))
                           (! (implies
                             (HasType @x7 x_05d41116fdcc7d95caaf95d3a215bd22_1)
                             ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                             (forall ((@x8 Term))
                              (! (implies
                                (HasType @x8 x_05d41116fdcc7d95caaf95d3a215bd22_1)
                                ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (HasType @x9 x_05d41116fdcc7d95caaf95d3a215bd22_1)
                                   ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (HasType
                                       @x10
                                       (FStar.Calc.calc_chain
                                        uu___586
                                        x_05d41116fdcc7d95caaf95d3a215bd22_1
                                        @x5
                                        @x7
                                        @x8))
                                      ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(34,3-39,47)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x11
                                           (Prims.squash (ApplyTT (ApplyTT @x6 @x8) @x9)))
                                          ;; def=FStar.Calc.fst(32,61-39,22); use=FStar.Calc.fst(37,10-39,22)
                                          (=
                                           x_97e6bff8dd2b4c4e6f034770e9fdf518_5
                                           (FStar.Calc.CalcStep
                                            uu___586
                                            x_05d41116fdcc7d95caaf95d3a215bd22_1
                                            @x5
                                            @x6
                                            @x7
                                            @x8
                                            @x9
                                            @x10
                                            @x11)))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Calc.fst(34,3-39,47)
                                         (and
                                          ;; def=FStar.Calc.fst(32,28-39,47); use=FStar.Calc.fst(39,45-39,47)
                                          (or
                                           label_4
                                           ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                           (Valid
                                            ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                            (Prims.precedes
                                             uu___586
                                             uu___586
                                             (Prims.list
                                              uu___586
                                              (FStar.Preorder.relation
                                               uu___586
                                               x_05d41116fdcc7d95caaf95d3a215bd22_1))
                                             (Prims.list
                                              uu___586
                                              (FStar.Preorder.relation
                                               uu___586
                                               x_05d41116fdcc7d95caaf95d3a215bd22_1))
                                             @x5
                                             x_7d21b70faae7b7b1c15ded0363c55a56_2))
                                           ;; def=FStar.Calc.fst(32,28-39,47); use=FStar.Calc.fst(39,45-39,47)
                                           (and
                                            ;; def=FStar.Calc.fst(32,28-32,30); use=FStar.Calc.fst(39,45-39,47)
                                            (Valid
                                             ;; def=FStar.Calc.fst(32,28-32,30); use=FStar.Calc.fst(39,45-39,47)
                                             (Prims.op_Equals_Equals_Equals
                                              uu___586
                                              (Prims.list
                                               uu___586
                                               (FStar.Preorder.relation
                                                uu___586
                                                x_05d41116fdcc7d95caaf95d3a215bd22_1))
                                              (Prims.list
                                               uu___586
                                               (FStar.Preorder.relation
                                                uu___586
                                                x_05d41116fdcc7d95caaf95d3a215bd22_1))
                                              @x5
                                              x_7d21b70faae7b7b1c15ded0363c55a56_2))
                                            ;; def=FStar.Calc.fst(32,52-39,47); use=FStar.Calc.fst(39,45-39,47)
                                            (or
                                             ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                             (Valid
                                              ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                              (Prims.precedes
                                               uu___586
                                               uu___586
                                               x_05d41116fdcc7d95caaf95d3a215bd22_1
                                               x_05d41116fdcc7d95caaf95d3a215bd22_1
                                               @x7
                                               x_66c5c4dfca54c5328906086249ab7785_3))
                                             ;; def=FStar.Calc.fst(32,52-39,47); use=FStar.Calc.fst(39,45-39,47)
                                             (and
                                              ;; def=FStar.Calc.fst(32,52-32,53); use=FStar.Calc.fst(39,45-39,47)
                                              (Valid
                                               ;; def=FStar.Calc.fst(32,52-32,53); use=FStar.Calc.fst(39,45-39,47)
                                               (Prims.op_Equals_Equals_Equals
                                                uu___586
                                                x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                @x7
                                                x_66c5c4dfca54c5328906086249ab7785_3))
                                              ;; def=FStar.Calc.fst(32,55-39,47); use=FStar.Calc.fst(39,45-39,47)
                                              (or
                                               ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                               (Valid
                                                ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                                (Prims.precedes
                                                 uu___586
                                                 uu___586
                                                 x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                 x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                 @x8
                                                 x_66c5c4dfca54c5328906086249ab7785_4))
                                               ;; def=FStar.Calc.fst(32,55-39,47); use=FStar.Calc.fst(39,45-39,47)
                                               (and
                                                ;; def=FStar.Calc.fst(32,55-32,56); use=FStar.Calc.fst(39,45-39,47)
                                                (Valid
                                                 ;; def=FStar.Calc.fst(32,55-32,56); use=FStar.Calc.fst(39,45-39,47)
                                                 (Prims.op_Equals_Equals_Equals
                                                  uu___586
                                                  x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                  x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                  @x8
                                                  x_66c5c4dfca54c5328906086249ab7785_4))
                                                ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                                (Valid
                                                 ;; def=FStar.Calc.fst(34,3-39,47); use=FStar.Calc.fst(39,45-39,47)
                                                 (Prims.precedes
                                                  uu___586
                                                  uu___586
                                                  (FStar.Calc.calc_chain
                                                   uu___586
                                                   x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                   @x5
                                                   @x7
                                                   @x8)
                                                  (FStar.Calc.calc_chain
                                                   uu___586
                                                   x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                   x_7d21b70faae7b7b1c15ded0363c55a56_2
                                                   x_66c5c4dfca54c5328906086249ab7785_3
                                                   x_66c5c4dfca54c5328906086249ab7785_4)
                                                  @x10
                                                  x_97e6bff8dd2b4c4e6f034770e9fdf518_5))))))))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Calc.fst(34,3-39,47)
                                          (forall ((@x12 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x12
                                               (FStar.Calc.calc_chain
                                                uu___586
                                                x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                @x5
                                                @x7
                                                @x8))
                                              ;; def=FStar.Calc.fst(32,61-39,20); use=FStar.Calc.fst(34,3-39,47)
                                              (= @x10 @x12))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(39,26-39,41)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x13 Prims.unit)
                                                 ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(39,26-39,41)
                                                 (Valid
                                                  ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(39,26-39,41)
                                                  (FStar.Calc.calc_chain_related
                                                   uu___586
                                                   x_05d41116fdcc7d95caaf95d3a215bd22_1
                                                   @x5
                                                   @x7
                                                   @x8)))
                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(39,26-39,41)
                                                (Valid
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(39,26-39,41)
                                                 (ApplyTT @x4 @x13)))
                                               :qid @query.17)))
                                            :qid @query.16))))
                                        :qid @query.15)))
                                     :qid @query.14)))
                                  :qid @query.13)))
                               :qid @query.12)))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9)))))
                 :qid @query.5)))
              :qid @query.4)))
           :qid @query.3)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Calc.elim_calc_chain, 1)
; STATUS: unsat
