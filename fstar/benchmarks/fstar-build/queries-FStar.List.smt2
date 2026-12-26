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
(declare-fun FStar.Pervasives.ex_post (Universe Term) Term)
(declare-fun FStar.Pervasives.ex_post_ (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.result (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.result@tok (Universe) Term)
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
(declare-fun Prims.exn () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; _: result a {pre} -> Prims.prop
(declare-fun Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.E ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 280)
  (=
   __@x0
   (FStar.Pervasives.E
    (FStar.Pervasives.E_@0 __@x0)
    (FStar.Pervasives.E_@a __@x0)
    (FStar.Pervasives.E_@e __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Err ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 285)
  (=
   __@x0
   (FStar.Pervasives.Err
    (FStar.Pervasives.Err_@0 __@x0)
    (FStar.Pervasives.Err_@a __@x0)
    (FStar.Pervasives.Err_@msg __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.V ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 275)
  (=
   __@x0
   (FStar.Pervasives.V
    (FStar.Pervasives.V_@0 __@x0)
    (FStar.Pervasives.V_@a __@x0)
    (FStar.Pervasives.V_@v __@x0)))))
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
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(375,4-375,5); use=FStar.Pervasives.fsti(375,4-375,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 280 (Term_constr_id (FStar.Pervasives.E @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.E @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.E))
  :named constructor_distinct_FStar.Pervasives.E))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(376,4-376,7); use=FStar.Pervasives.fsti(376,4-376,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 285 (Term_constr_id (FStar.Pervasives.Err @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Err @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Err))
  :named constructor_distinct_FStar.Pervasives.Err))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(374,4-374,5); use=FStar.Pervasives.fsti(374,4-374,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 275 (Term_constr_id (FStar.Pervasives.V @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.V @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.V))
  :named constructor_distinct_FStar.Pervasives.V))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 268 (Term_constr_id (FStar.Pervasives.result @u0 @x1)))
    :pattern ((FStar.Pervasives.result @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.result))
  :named constructor_distinct_FStar.Pervasives.result))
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
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (= 329 (Term_constr_id Prims.exn)) :named constructor_distinct_Prims.exn))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe))
   (! (= 269 (Term_constr_id (FStar.Pervasives.result@tok @u0)))
    :pattern ((FStar.Pervasives.result@tok @u0))
    :qid fresh_token_FStar.Pervasives.result@tok))
  :named fresh_token_FStar.Pervasives.result@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named function_token_typing_Prims.exn))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,62); use=FStar.Pervasives.fsti(382,37-382,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
  :named kinding_Tm_arrow_88f050261f8a011f779d0bbfebf5a5ba))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.ex_post'; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(382,37-382,54); use=FStar.Pervasives.fsti(382,37-382,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
  :named refinement_kinding_Tm_refine_fca0d06d950a9c77646cc3d37a5f0eda))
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
;;; Fact-ids: Name FStar.Pervasives.result; Namespace FStar.Pervasives; Name FStar.Pervasives.V; Namespace FStar.Pervasives; Name FStar.Pervasives.E; Namespace FStar.Pervasives; Name FStar.Pervasives.Err; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(373,5-373,11); use=FStar.Pervasives.fsti(373,5-373,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Pervasives.result@tok @u0) @x1) (FStar.Pervasives.result @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.result@tok @u0) @x1))
    :pattern ((FStar.Pervasives.result @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.result@tok))
  :named token_correspondence_FStar.Pervasives.result@tok))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
; free var typing
;;; Fact-ids: Name Prims.exn; Namespace Prims
(assert
 (! (HasType Prims.exn (Tm_type U_zero)) :named typing_Prims.exn))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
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
(declare-fun uu___161 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.nth (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.nth@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (l: Prims.list 'a) (n: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post 'a).
;     (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post 'a).
;         (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(n < 0 = true) ==>
;         (forall (b: Prims.bool).
;             (forall (k: FStar.Pervasives.ex_post 'a).
;                 (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;                 n < 0 == b ==>
;                 (forall (k: FStar.Pervasives.ex_post 'a).
;                     (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)}
;                         k rb) ==>
;                     (forall (k: FStar.Pervasives.ex_post 'a).
;                         (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)}
;                             k rb) ==>
;                         (forall (k: FStar.Pervasives.ex_post 'a).
;                             (forall (rb: FStar.Pervasives.result 'a).
;                                 {:pattern Prims.guard_free (k rb)}
;                                 k rb) ==>
;                             n = 0 == true ==>
;                             (forall (k: FStar.Pervasives.ex_post 'a).
;                                 (forall (rb: FStar.Pervasives.result 'a).
;                                     {:pattern Prims.guard_free (k rb)}
;                                     k rb) ==>
;                                 (forall (k: FStar.Pervasives.ex_post 'a).
;                                     (forall (rb: FStar.Pervasives.result 'a).
;                                         {:pattern Prims.guard_free (k rb)}
;                                         k rb) ==>
;                                     ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False))) /\
;                         (~(n = 0 = true) ==>
;                           (forall (b: Prims.bool).
;                               (forall (k: FStar.Pervasives.ex_post 'a).
;                                   (forall (rb: FStar.Pervasives.result 'a).
;                                       {:pattern Prims.guard_free (k rb)}
;                                       k rb) ==>
;                                   n = 0 == b ==>
;                                   (forall (k: FStar.Pervasives.ex_post 'a).
;                                       (forall (rb: FStar.Pervasives.result 'a).
;                                           {:pattern Prims.guard_free (k rb)}
;                                           k rb) ==>
;                                       (forall (k: FStar.Pervasives.ex_post 'a).
;                                           (forall (rb: FStar.Pervasives.result 'a).
;                                               {:pattern Prims.guard_free (k rb)}
;                                               k rb) ==>
;                                           ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)))
;                               <:
;                               Prims.prop)))))
;             <:
;             Prims.prop))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec nth’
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
       (HasType @x0 (Tm_type uu___161))
       (HasType @x1 (Prims.list uu___161 @x0))
       (HasType @x2 Prims.int))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.ex_post uu___161 @x0))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(77,2-87,33)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Pervasives.ex_post uu___161 @x0))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(77,2-87,33)
             (not
              ;; def=FStar.List.fst(77,5-77,10); use=FStar.List.fst(77,5-77,10)
              (= (Prims.op_LessThan @x2 (BoxInt 0)) (BoxBool true))))
            ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(77,2-87,33)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 Prims.bool)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 (FStar.Pervasives.ex_post uu___161 @x0))
                   ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                   (forall ((@x7 Term))
                    (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                     (Valid
                      ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                      (ApplyTT @x6 @x7))
                     :pattern ((ApplyTT @x6 @x7))
                     :qid @query.7))
                   ;; def=FStar.List.fst(77,5-87,33); use=FStar.List.fst(77,5-87,33)
                   (= (Prims.op_LessThan @x2 (BoxInt 0)) @x5))
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (FStar.Pervasives.ex_post uu___161 @x0))
                      ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(77,2-87,33)
                      (forall ((@x8 Term))
                       (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                        (Valid
                         ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                         (ApplyTT @x7 @x8))
                        :pattern ((ApplyTT @x7 @x8))
                        :qid @query.9)))
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 (FStar.Pervasives.ex_post uu___161 @x0))
                         ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                         (forall ((@x9 Term))
                          (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                           (Valid
                            ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                            (ApplyTT @x8 @x9))
                           :pattern ((ApplyTT @x8 @x9))
                           :qid @query.11)))
                        ;; def=FStar.Pervasives.fsti(410,2-410,39); use=FStar.List.fst(77,2-87,33)
                        (and
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 (FStar.Pervasives.ex_post uu___161 @x0))
                             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                             (forall ((@x10 Term))
                              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                               (Valid
                                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                (ApplyTT @x9 @x10))
                               :pattern ((ApplyTT @x9 @x10))
                               :qid @query.13))
                             ;; def=FStar.List.fst(80,7-80,12); use=FStar.List.fst(80,7-80,12)
                             (= (Prims.op_Equality Prims.int @x2 (BoxInt 0)) (BoxBool true)))
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType @x10 (FStar.Pervasives.ex_post uu___161 @x0))
                                ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(77,2-87,33)
                                (forall ((@x11 Term))
                                 (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                                  (Valid
                                   ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                                   (ApplyTT @x10 @x11))
                                  :pattern ((ApplyTT @x10 @x11))
                                  :qid @query.15)))
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 (FStar.Pervasives.ex_post uu___161 @x0))
                                   ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                                   (forall ((@x12 Term))
                                    (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                     (Valid
                                      ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                      (ApplyTT @x11 @x12))
                                     :pattern ((ApplyTT @x11 @x12))
                                     :qid @query.17))
                                   ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(81,12-81,13)
                                   (not
                                    ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(81,12-81,13)
                                    (BoxBool_proj_0 (Prims.uu___is_Nil uu___161 @x0 @x1)))
                                   ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(81,12-81,13)
                                   (not
                                    ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(81,12-81,13)
                                    (BoxBool_proj_0 (Prims.uu___is_Cons uu___161 @x0 @x1))))
                                  label_1)
                                 :qid @query.16)))
                              :qid @query.14)))
                           :qid @query.12))
                         (implies
                          ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(77,2-87,33)
                          (not
                           ;; def=FStar.List.fst(80,7-80,12); use=FStar.List.fst(80,7-80,12)
                           (= (Prims.op_Equality Prims.int @x2 (BoxInt 0)) (BoxBool true)))
                          ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(77,2-87,33)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 Prims.bool)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 (FStar.Pervasives.ex_post uu___161 @x0))
                                 ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                                 (forall ((@x11 Term))
                                  (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                   (Valid
                                    ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                    (ApplyTT @x10 @x11))
                                   :pattern ((ApplyTT @x10 @x11))
                                   :qid @query.20))
                                 ;; def=FStar.List.fst(80,7-87,33); use=FStar.List.fst(80,7-87,33)
                                 (= (Prims.op_Equality Prims.int @x2 (BoxInt 0)) @x9))
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 (FStar.Pervasives.ex_post uu___161 @x0))
                                    ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(77,2-87,33)
                                    (forall ((@x12 Term))
                                     (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                                      (Valid
                                       ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(77,2-87,33)
                                       (ApplyTT @x11 @x12))
                                      :pattern ((ApplyTT @x11 @x12))
                                      :qid @query.22)))
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 (FStar.Pervasives.ex_post uu___161 @x0))
                                       ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(77,2-87,33)
                                       (forall ((@x13 Term))
                                        (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                         (Valid
                                          ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(77,2-87,33)
                                          (ApplyTT @x12 @x13))
                                         :pattern ((ApplyTT @x12 @x13))
                                         :qid @query.24))
                                       ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(85,12-85,13)
                                       (not
                                        ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(85,12-85,13)
                                        (BoxBool_proj_0 (Prims.uu___is_Nil uu___161 @x0 @x1)))
                                       ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(85,12-85,13)
                                       (not
                                        ;; def=FStar.List.fst(76,12-76,13); use=FStar.List.fst(85,12-85,13)
                                        (BoxBool_proj_0 (Prims.uu___is_Cons uu___161 @x0 @x1))))
                                      label_2)
                                     :qid @query.23)))
                                  :qid @query.21)))
                               :qid @query.19)))
                            :qid @query.18)))))
                       :qid @query.10)))
                    :qid @query.8)))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (FStar.List.nth, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.unit () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
(declare-fun uu___88 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.iter (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.iter@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(93,20-94,14); use=FStar.List.fst(94,8-94,14)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(93,20-94,14); use=FStar.List.fst(94,8-94,14)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b))
  :named non_total_function_typing_Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b))
; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.All.ML Prims.unit)) (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post Prims.unit).
;     (forall (rb: FStar.Pervasives.result Prims.unit). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post Prims.unit).
;         (forall (rb: FStar.Pervasives.result Prims.unit). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iter’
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
       (HasType @x0 (Tm_type uu___88))
       (HasType @x1 (Non_total_Tm_arrow_b4af7616f69a6950b592ae178f221c8b @x0))
       (HasType @x2 (Prims.list uu___88 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.ex_post U_zero Prims.unit))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(94,19-96,37)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(94,19-96,37)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(94,19-96,37)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Pervasives.ex_post U_zero Prims.unit))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(94,19-96,37)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(94,19-96,37)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(94,19-96,37)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(94,15-94,16); use=FStar.List.fst(94,25-94,26)
             (not
              ;; def=FStar.List.fst(94,15-94,16); use=FStar.List.fst(94,25-94,26)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___88 @x0 @x2)))
             ;; def=FStar.List.fst(94,15-94,16); use=FStar.List.fst(94,25-94,26)
             (not
              ;; def=FStar.List.fst(94,15-94,16); use=FStar.List.fst(94,25-94,26)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___88 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.iter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___117 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.iteri_aux (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.iteri_aux@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(100,23-101,19); use=FStar.List.fst(101,8-101,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(100,23-101,19); use=FStar.List.fst(101,8-101,19)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce))
  :named non_total_function_typing_Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce))
; Encoding query formula : forall ('a: Type)
;   (i: Prims.int)
;   (f: (_: Prims.int -> _: 'a -> FStar.All.ML Prims.unit))
;   (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post Prims.unit).
;     (forall (rb: FStar.Pervasives.result Prims.unit). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post Prims.unit).
;         (forall (rb: FStar.Pervasives.result Prims.unit). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec iteri_aux’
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
       (HasType @x0 (Tm_type uu___117))
       (HasType @x1 Prims.int)
       (HasType @x2 (Non_total_Tm_arrow_1ef2939af8d25df9e8c506db04b7ffce @x0))
       (HasType @x3 (Prims.list uu___117 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.ex_post U_zero Prims.unit))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(101,26-103,40)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(101,26-103,40)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(101,26-103,40)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.ex_post U_zero Prims.unit))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(101,26-103,40)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(101,26-103,40)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(101,26-103,40)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.List.fst(101,22-101,23); use=FStar.List.fst(101,32-101,33)
             (not
              ;; def=FStar.List.fst(101,22-101,23); use=FStar.List.fst(101,32-101,33)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___117 @x0 @x3)))
             ;; def=FStar.List.fst(101,22-101,23); use=FStar.List.fst(101,32-101,33)
             (not
              ;; def=FStar.List.fst(101,22-101,23); use=FStar.List.fst(101,32-101,33)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___117 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.iteri_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___141 () Universe)
; universe local constant
(declare-fun uu___140 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.map (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.map@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(116,12-116,13); use=FStar.List.fst(116,12-116,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(116,12-116,13); use=FStar.List.fst(116,12-116,13)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4))
  :named non_total_function_typing_Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.All.ML 'b)) (x: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map’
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
       (HasType @x0 (Tm_type uu___141))
       (HasType @x1 (Tm_type uu___140))
       (HasType @x2 (Non_total_Tm_arrow_d7053ad9da792158c9550c55b7d131f4 @x0 @x1))
       (HasType @x3 (Prims.list uu___141 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.ex_post uu___140 (Prims.list uu___140 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(116,18-118,26)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(116,18-118,26)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(116,18-118,26)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.ex_post uu___140 (Prims.list uu___140 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(116,18-118,26)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(116,18-118,26)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(116,18-118,26)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.List.fst(116,14-116,15); use=FStar.List.fst(116,24-116,25)
             (not
              ;; def=FStar.List.fst(116,14-116,15); use=FStar.List.fst(116,24-116,25)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___141 @x0 @x3)))
             ;; def=FStar.List.fst(116,14-116,15); use=FStar.List.fst(116,24-116,25)
             (not
              ;; def=FStar.List.fst(116,14-116,15); use=FStar.List.fst(116,24-116,25)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___141 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___166 () Universe)
; universe local constant
(declare-fun uu___165 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.mapi_init (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.mapi_init@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(130,16-131,19); use=FStar.List.fst(131,8-131,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(130,16-131,19); use=FStar.List.fst(131,8-131,19)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791))
  :named non_total_function_typing_Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: Prims.int -> _: 'a -> FStar.All.ML 'b))
;   (l: Prims.list 'a)
;   (i: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mapi_init’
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
       (HasType @x0 (Tm_type uu___166))
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (Non_total_Tm_arrow_c2217a7b34480a70dcbffa8cf9352791 @x0 @x1))
       (HasType @x3 (Prims.list uu___166 @x0))
       (HasType @x4 Prims.int))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.ex_post uu___165 (Prims.list uu___165 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(131,26-133,48)
          (forall ((@x6 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(131,26-133,48)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(131,26-133,48)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.Pervasives.ex_post uu___165 (Prims.list uu___165 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(131,26-133,48)
             (forall ((@x7 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(131,26-133,48)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(131,26-133,48)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.List.fst(131,20-131,21); use=FStar.List.fst(131,32-131,33)
             (not
              ;; def=FStar.List.fst(131,20-131,21); use=FStar.List.fst(131,32-131,33)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___166 @x0 @x3)))
             ;; def=FStar.List.fst(131,20-131,21); use=FStar.List.fst(131,32-131,33)
             (not
              ;; def=FStar.List.fst(131,20-131,21); use=FStar.List.fst(131,32-131,33)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___166 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.mapi_init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___134 () Universe)
; universe local constant
(declare-fun uu___133 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.concatMap (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.concatMap@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(149,25-150,19); use=FStar.List.fst(150,8-150,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(149,25-150,19); use=FStar.List.fst(150,8-150,19)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63))
  :named non_total_function_typing_Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.All.ML (Prims.list 'b))) (_: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec concatMap’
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
       (HasType @x0 (Tm_type uu___134))
       (HasType @x1 (Tm_type uu___133))
       (HasType @x2 (Non_total_Tm_arrow_6a24e2dc2f839dfad0ccb173e37bbf63 @x0 @x1))
       (HasType @x3 (Prims.list uu___134 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.ex_post uu___133 (Prims.list uu___133 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(150,22-155,12)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(150,22-155,12)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(150,22-155,12)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.ex_post uu___133 (Prims.list uu___133 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(150,22-155,12)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(150,22-155,12)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(150,22-155,12)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.List.fst(150,22-155,12); use=FStar.List.fst(150,22-155,12)
             (not
              ;; def=FStar.List.fst(150,22-155,12); use=FStar.List.fst(150,22-155,12)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___134 @x0 @x3)))
             ;; def=FStar.List.fst(150,22-155,12); use=FStar.List.fst(150,22-155,12)
             (not
              ;; def=FStar.List.fst(150,22-155,12); use=FStar.List.fst(150,22-155,12)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___134 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.concatMap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___122 () Universe)
; universe local constant
(declare-fun uu___121 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.fold_left (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.fold_left@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(183,18-183,19); use=FStar.List.fst(183,18-183,19)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(183,18-183,19); use=FStar.List.fst(183,18-183,19)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344))
  :named non_total_function_typing_Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> _: 'b -> FStar.All.ML 'a)) (x: 'a) (y: Prims.list 'b).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post 'a).
;     (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post 'a).
;         (forall (rb: FStar.Pervasives.result 'a). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? y) /\ ~(Cons? y) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_left’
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
       (HasType @x0 (Tm_type uu___122))
       (HasType @x1 (Tm_type uu___121))
       (HasType @x2 (Non_total_Tm_arrow_930fca64039ac140b481f1c5376d2344 @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.list uu___121 @x1)))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.ex_post uu___122 @x0))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(183,26-185,37)
          (forall ((@x6 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(183,26-185,37)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(183,26-185,37)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.Pervasives.ex_post uu___122 @x0))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(183,26-185,37)
             (forall ((@x7 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(183,26-185,37)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(183,26-185,37)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.List.fst(183,22-183,23); use=FStar.List.fst(183,32-183,33)
             (not
              ;; def=FStar.List.fst(183,22-183,23); use=FStar.List.fst(183,32-183,33)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___121 @x1 @x4)))
             ;; def=FStar.List.fst(183,22-183,23); use=FStar.List.fst(183,32-183,33)
             (not
              ;; def=FStar.List.fst(183,22-183,23); use=FStar.List.fst(183,32-183,33)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___121 @x1 @x4))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.fold_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___119 () Universe)
; universe local constant
(declare-fun uu___118 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.fold_right (Universe Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.fold_right@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(203,19-203,20); use=FStar.List.fst(203,19-203,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(203,19-203,20); use=FStar.List.fst(203,19-203,20)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404))
  :named non_total_function_typing_Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> _: 'b -> FStar.All.ML 'b)) (l: Prims.list 'a) (x: 'b).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post 'b).
;     (forall (rb: FStar.Pervasives.result 'b). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post 'b).
;         (forall (rb: FStar.Pervasives.result 'b). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold_right’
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
       (HasType @x0 (Tm_type uu___119))
       (HasType @x1 (Tm_type uu___118))
       (HasType @x2 (Non_total_Tm_arrow_aa583e85a0b1972b364542625fd38404 @x0 @x1))
       (HasType @x3 (Prims.list uu___119 @x0))
       (HasType @x4 @x1))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.ex_post uu___118 @x1))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(203,27-205,38)
          (forall ((@x6 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(203,27-205,38)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(203,27-205,38)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.Pervasives.ex_post uu___118 @x1))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(203,27-205,38)
             (forall ((@x7 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(203,27-205,38)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(203,27-205,38)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.List.fst(203,21-203,22); use=FStar.List.fst(203,33-203,34)
             (not
              ;; def=FStar.List.fst(203,21-203,22); use=FStar.List.fst(203,33-203,34)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___119 @x0 @x3)))
             ;; def=FStar.List.fst(203,21-203,22); use=FStar.List.fst(203,33-203,34)
             (not
              ;; def=FStar.List.fst(203,21-203,22); use=FStar.List.fst(203,33-203,34)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___119 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.fold_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.filter (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.filter@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(213,22-214,16); use=FStar.List.fst(214,8-214,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(213,22-214,16); use=FStar.List.fst(214,8-214,16)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
  :named non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.All.ML Prims.bool)) (_: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'a)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'a)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'a)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'a)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec filter’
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
       (HasType @x0 (Tm_type uu___148))
       (HasType @x1 (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x0))
       (HasType @x2 (Prims.list uu___148 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.ex_post uu___148 (Prims.list uu___148 @x0)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(214,19-216,61)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(214,19-216,61)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(214,19-216,61)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Pervasives.ex_post uu___148 (Prims.list uu___148 @x0)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(214,19-216,61)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(214,19-216,61)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(214,19-216,61)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(214,19-216,61); use=FStar.List.fst(214,19-216,61)
             (not
              ;; def=FStar.List.fst(214,19-216,61); use=FStar.List.fst(214,19-216,61)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___148 @x0 @x2)))
             ;; def=FStar.List.fst(214,19-216,61); use=FStar.List.fst(214,19-216,61)
             (not
              ;; def=FStar.List.fst(214,19-216,61); use=FStar.List.fst(214,19-216,61)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___148 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.filter, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___115 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.for_all (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.for_all@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(222,23-223,17); use=FStar.List.fst(223,8-223,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(222,23-223,17); use=FStar.List.fst(223,8-223,17)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
  :named non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.All.ML Prims.bool)) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post Prims.bool).
;     (forall (rb: FStar.Pervasives.result Prims.bool). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post Prims.bool).
;         (forall (rb: FStar.Pervasives.result Prims.bool). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec for_all’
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
       (HasType @x0 (Tm_type uu___115))
       (HasType @x1 (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x0))
       (HasType @x2 (Prims.list uu___115 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.ex_post U_zero Prims.bool))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(223,22-225,52)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(223,22-225,52)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(223,22-225,52)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Pervasives.ex_post U_zero Prims.bool))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(223,22-225,52)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(223,22-225,52)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(223,22-225,52)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(223,18-223,19); use=FStar.List.fst(223,28-223,29)
             (not
              ;; def=FStar.List.fst(223,18-223,19); use=FStar.List.fst(223,28-223,29)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___115 @x0 @x2)))
             ;; def=FStar.List.fst(223,18-223,19); use=FStar.List.fst(223,28-223,29)
             (not
              ;; def=FStar.List.fst(223,18-223,19); use=FStar.List.fst(223,28-223,29)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___115 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.for_all, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___140 () Universe)
; universe local constant
(declare-fun uu___139 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.collect (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.collect@tok (Universe Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(244,23-245,17); use=FStar.List.fst(245,8-245,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(244,23-245,17); use=FStar.List.fst(245,8-245,17)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9))
  :named non_total_function_typing_Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9))
; Encoding query formula : forall ('a: Type) ('b: Type) (f: (_: 'a -> FStar.All.ML (Prims.list 'b))) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec collect’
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
       (HasType @x1 (Tm_type uu___139))
       (HasType @x2 (Non_total_Tm_arrow_c76d9eec88c50597a283f010ba710be9 @x0 @x1))
       (HasType @x3 (Prims.list uu___140 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.ex_post uu___139 (Prims.list uu___139 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(245,22-247,44)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(245,22-247,44)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(245,22-247,44)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.ex_post uu___139 (Prims.list uu___139 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(245,22-247,44)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(245,22-247,44)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(245,22-247,44)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.List.fst(245,18-245,19); use=FStar.List.fst(245,28-245,29)
             (not
              ;; def=FStar.List.fst(245,18-245,19); use=FStar.List.fst(245,28-245,29)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___140 @x0 @x3)))
             ;; def=FStar.List.fst(245,18-245,19); use=FStar.List.fst(245,28-245,29)
             (not
              ;; def=FStar.List.fst(245,18-245,19); use=FStar.List.fst(245,28-245,29)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___140 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.collect, 1)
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
(declare-fun uu___120 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.tryFind (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.tryFind@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(253,23-254,17); use=FStar.List.fst(254,8-254,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(253,23-254,17); use=FStar.List.fst(254,8-254,17)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
  :named non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
; Encoding query formula : forall ('a: Type) (p: (_: 'a -> FStar.All.ML Prims.bool)) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'a)).
;     (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'a)).
;         {:pattern Prims.guard_free (k rb)}
;         k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'a)).
;         (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'a)).
;             {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec tryFind’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x0))
       (HasType @x2 (Prims.list uu___120 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (FStar.Pervasives.ex_post uu___120 (FStar.Pervasives.Native.option uu___120 @x0)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(254,22-256,54)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(254,22-256,54)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(254,22-256,54)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (FStar.Pervasives.ex_post uu___120 (FStar.Pervasives.Native.option uu___120 @x0)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(254,22-256,54)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(254,22-256,54)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(254,22-256,54)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(254,18-254,19); use=FStar.List.fst(254,28-254,29)
             (not
              ;; def=FStar.List.fst(254,18-254,19); use=FStar.List.fst(254,28-254,29)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___120 @x0 @x2)))
             ;; def=FStar.List.fst(254,18-254,19); use=FStar.List.fst(254,28-254,29)
             (not
              ;; def=FStar.List.fst(254,18-254,19); use=FStar.List.fst(254,28-254,29)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___120 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.tryFind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
; universe local constant
(declare-fun uu___147 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.tryPick (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.tryPick@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(262,23-263,17); use=FStar.List.fst(263,8-263,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(262,23-263,17); use=FStar.List.fst(263,8-263,17)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162))
  :named non_total_function_typing_Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.All.ML (FStar.Pervasives.Native.option 'b)))
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;     (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;         {:pattern Prims.guard_free (k rb)}
;         k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;         (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;             {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (~(Nil? l) ==>
;           (forall (b: 'a) (b: Prims.list 'a).
;               (forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;                   (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                       {:pattern Prims.guard_free (k rb)}
;                       k rb) ==>
;                   l == b :: b ==>
;                   (forall (k: FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;                       (forall (rb: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                           {:pattern Prims.guard_free (k rb)}
;                           k rb) ==>
;                       (forall (r: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                           (match r with
;                             | FStar.Pervasives.V ra1 ->
;                               forall (k:
;                                 FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;                                 (forall (rb:
;                                     FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                                     {:pattern Prims.guard_free (k rb)}
;                                     k rb) ==>
;                                 (forall (k:
;                                     FStar.Pervasives.ex_post (FStar.Pervasives.Native.option 'b)).
;                                     (forall (rb:
;                                         FStar.Pervasives.result (FStar.Pervasives.Native.option 'b))
;                                       .
;                                         {:pattern Prims.guard_free (k rb)}
;                                         k rb) ==>
;                                     ~(Some? ra1) /\ ~(None? ra1) ==> Prims.l_False)
;                             | FStar.Pervasives.E _ -> Prims.l_True
;                             | FStar.Pervasives.Err _ -> Prims.l_True)
;                           <:
;                           Prims.prop)))
;               <:
;               Prims.prop)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec tryPick’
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
       (HasType @x0 (Tm_type uu___148))
       (HasType @x1 (Tm_type uu___147))
       (HasType @x2 (Non_total_Tm_arrow_937c768bc567f794e56c80e8226f0162 @x0 @x1))
       (HasType @x3 (Prims.list uu___148 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (FStar.Pervasives.ex_post uu___147 (FStar.Pervasives.Native.option uu___147 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(263,22-268,31)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(263,22-268,31)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(263,22-268,31)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Pervasives.ex_post uu___147 (FStar.Pervasives.Native.option uu___147 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(263,22-268,31)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.fst(263,22-268,31)
            (and
             (implies
              ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
              (and
               ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
               (not
                ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___148 @x0 @x3)))
               ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
               (not
                ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___148 @x0 @x3))))
              label_1)
             (implies
              ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(263,22-268,31)
              (not
               ;; def=FStar.List.fst(263,18-263,19); use=FStar.List.fst(263,28-263,29)
               (BoxBool_proj_0 (Prims.uu___is_Nil uu___148 @x0 @x3)))
              ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(263,22-268,31)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(263,22-268,31)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Prims.list uu___148 @x0))
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType
                         @x8
                         (FStar.Pervasives.ex_post
                          uu___147
                          (FStar.Pervasives.Native.option uu___147 @x1)))
                        ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(263,22-268,31)
                        (forall ((@x9 Term))
                         (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                          (Valid
                           ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                           (ApplyTT @x8 @x9))
                          :pattern ((ApplyTT @x8 @x9))
                          :qid @query.8))
                        ;; def=FStar.List.fst(263,18-265,12); use=FStar.List.fst(263,28-265,12)
                        (= @x3 (Prims.Cons uu___148 @x0 @x6 @x7)))
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType
                            @x9
                            (FStar.Pervasives.ex_post
                             uu___147
                             (FStar.Pervasives.Native.option uu___147 @x1)))
                           ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(263,22-268,31)
                           (forall ((@x10 Term))
                            (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                             (Valid
                              ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                              (ApplyTT @x9 @x10))
                             :pattern ((ApplyTT @x9 @x10))
                             :qid @query.10)))
                          ;; def=FStar.All.fsti(48,49-48,73); use=FStar.List.fst(266,13-266,14)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType
                              @x10
                              (FStar.Pervasives.result
                               uu___147
                               (FStar.Pervasives.Native.option uu___147 @x1)))
                             (let ((@lb11 @x10))
                              (ite
                               (is-FStar.Pervasives.V @lb11)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x12
                                    (FStar.Pervasives.ex_post
                                     uu___147
                                     (FStar.Pervasives.Native.option uu___147 @x1)))
                                   ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(263,22-268,31)
                                   (forall ((@x13 Term))
                                    (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(263,22-268,31)
                                     (Valid
                                      ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(263,22-268,31)
                                      (ApplyTT @x12 @x13))
                                     :pattern ((ApplyTT @x12 @x13))
                                     :qid @query.13)))
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x13
                                       (FStar.Pervasives.ex_post
                                        uu___147
                                        (FStar.Pervasives.Native.option uu___147 @x1)))
                                      ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(263,22-268,31)
                                      (forall ((@x14 Term))
                                       (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                                        (Valid
                                         ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(263,22-268,31)
                                         (ApplyTT @x13 @x14))
                                        :pattern ((ApplyTT @x13 @x14))
                                        :qid @query.15))
                                      ;; def=FStar.List.fst(266,13-266,17); use=FStar.List.fst(266,13-266,17)
                                      (not
                                       ;; def=FStar.List.fst(266,13-266,17); use=FStar.List.fst(266,13-266,17)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_Some
                                         uu___147
                                         @x1
                                         (FStar.Pervasives.V_@v @lb11))))
                                      ;; def=FStar.List.fst(266,13-266,17); use=FStar.List.fst(266,13-266,17)
                                      (not
                                       ;; def=FStar.List.fst(266,13-266,17); use=FStar.List.fst(266,13-266,17)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_None
                                         uu___147
                                         @x1
                                         (FStar.Pervasives.V_@v @lb11)))))
                                     label_2)
                                    :qid @query.14)))
                                 :qid @query.12))
                               (implies
                                (and
                                 (not (is-FStar.Pervasives.E @lb11))
                                 (not (is-FStar.Pervasives.Err @lb11)))
                                Unreachable))))
                            :qid @query.11)))
                         :qid @query.9)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))))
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

; QUERY ID: (FStar.List.tryPick, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___178 () Universe)
; universe local constant
(declare-fun uu___177 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.choose (Universe Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.choose@tok (Universe Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(274,22-275,16); use=FStar.List.fst(275,8-275,16)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(274,22-275,16); use=FStar.List.fst(275,8-275,16)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b))
  :named non_total_function_typing_Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.All.ML (FStar.Pervasives.Native.option 'b)))
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (~(Nil? l) ==>
;           (forall (b: 'a) (b: Prims.list 'a).
;               (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                   (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                       {:pattern Prims.guard_free (k rb)}
;                       k rb) ==>
;                   l == b :: b ==>
;                   (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                       (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                           {:pattern Prims.guard_free (k rb)}
;                           k rb) ==>
;                       (forall (r: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                           (match r with
;                             | FStar.Pervasives.V ra1 ->
;                               forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                                 (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                                     {:pattern Prims.guard_free (k rb)}
;                                     k rb) ==>
;                                 (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                                     (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                                         {:pattern Prims.guard_free (k rb)}
;                                         k rb) ==>
;                                     ~(Some? ra1) /\ ~(None? ra1) ==> Prims.l_False)
;                             | FStar.Pervasives.E _ -> Prims.l_True
;                             | FStar.Pervasives.Err _ -> Prims.l_True)
;                           <:
;                           Prims.prop)))
;               <:
;               Prims.prop)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec choose’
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
       (HasType @x0 (Tm_type uu___178))
       (HasType @x1 (Tm_type uu___177))
       (HasType @x2 (Non_total_Tm_arrow_9bde091018b11808eaed0bc1aebb6e3b @x0 @x1))
       (HasType @x3 (Prims.list uu___178 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(275,21-280,30)
          (forall ((@x5 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(275,21-280,30)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(275,21-280,30)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(275,21-280,30)
             (forall ((@x6 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.fst(275,21-280,30)
            (and
             (implies
              ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
              (and
               ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
               (not
                ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___178 @x0 @x3)))
               ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
               (not
                ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___178 @x0 @x3))))
              label_1)
             (implies
              ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(275,21-280,30)
              (not
               ;; def=FStar.List.fst(275,17-275,18); use=FStar.List.fst(275,27-275,28)
               (BoxBool_proj_0 (Prims.uu___is_Nil uu___178 @x0 @x3)))
              ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(275,21-280,30)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(275,21-280,30)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Prims.list uu___178 @x0))
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
                        ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(275,21-280,30)
                        (forall ((@x9 Term))
                         (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                          (Valid
                           ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                           (ApplyTT @x8 @x9))
                          :pattern ((ApplyTT @x8 @x9))
                          :qid @query.8))
                        ;; def=FStar.List.fst(275,17-277,12); use=FStar.List.fst(275,27-277,12)
                        (= @x3 (Prims.Cons uu___178 @x0 @x6 @x7)))
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType
                            @x9
                            (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
                           ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(275,21-280,30)
                           (forall ((@x10 Term))
                            (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                             (Valid
                              ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                              (ApplyTT @x9 @x10))
                             :pattern ((ApplyTT @x9 @x10))
                             :qid @query.10)))
                          ;; def=FStar.All.fsti(48,49-48,73); use=FStar.List.fst(278,13-278,14)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType
                              @x10
                              (FStar.Pervasives.result
                               uu___177
                               (FStar.Pervasives.Native.option uu___177 @x1)))
                             (let ((@lb11 @x10))
                              (ite
                               (is-FStar.Pervasives.V @lb11)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x12
                                    (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
                                   ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(275,21-280,30)
                                   (forall ((@x13 Term))
                                    (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(275,21-280,30)
                                     (Valid
                                      ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(275,21-280,30)
                                      (ApplyTT @x12 @x13))
                                     :pattern ((ApplyTT @x12 @x13))
                                     :qid @query.13)))
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x13
                                       (FStar.Pervasives.ex_post uu___177 (Prims.list uu___177 @x1)))
                                      ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(275,21-280,30)
                                      (forall ((@x14 Term))
                                       (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                                        (Valid
                                         ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(275,21-280,30)
                                         (ApplyTT @x13 @x14))
                                        :pattern ((ApplyTT @x13 @x14))
                                        :qid @query.15))
                                      ;; def=FStar.List.fst(278,13-278,17); use=FStar.List.fst(278,13-278,17)
                                      (not
                                       ;; def=FStar.List.fst(278,13-278,17); use=FStar.List.fst(278,13-278,17)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_Some
                                         uu___177
                                         @x1
                                         (FStar.Pervasives.V_@v @lb11))))
                                      ;; def=FStar.List.fst(278,13-278,17); use=FStar.List.fst(278,13-278,17)
                                      (not
                                       ;; def=FStar.List.fst(278,13-278,17); use=FStar.List.fst(278,13-278,17)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_None
                                         uu___177
                                         @x1
                                         (FStar.Pervasives.V_@v @lb11)))))
                                     label_2)
                                    :qid @query.14)))
                                 :qid @query.12))
                               (implies
                                (and
                                 (not (is-FStar.Pervasives.E @lb11))
                                 (not (is-FStar.Pervasives.Err @lb11)))
                                Unreachable))))
                            :qid @query.11)))
                         :qid @query.9)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))))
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

; QUERY ID: (FStar.List.choose, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___222 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.partition (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.partition@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(287,25-288,19); use=FStar.List.fst(288,8-288,19)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(287,25-288,19); use=FStar.List.fst(288,8-288,19)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
  :named non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
; Encoding query formula : forall ('a: Type) (f: (_: 'a -> FStar.All.ML Prims.bool)) (_: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;         {:pattern Prims.guard_free (k rb)}
;         k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;             {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec partition’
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
       (HasType @x0 (Tm_type uu___222))
       (HasType @x1 (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x0))
       (HasType @x2 (Prims.list uu___222 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (FStar.Pervasives.ex_post
            uu___222
            (FStar.Pervasives.Native.tuple2
             uu___222
             uu___222
             (Prims.list uu___222 @x0)
             (Prims.list uu___222 @x0))))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(288,22-294,20)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(288,22-294,20)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(288,22-294,20)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (FStar.Pervasives.ex_post
               uu___222
               (FStar.Pervasives.Native.tuple2
                uu___222
                uu___222
                (Prims.list uu___222 @x0)
                (Prims.list uu___222 @x0))))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(288,22-294,20)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(288,22-294,20)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(288,22-294,20)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(288,22-294,20); use=FStar.List.fst(288,22-294,20)
             (not
              ;; def=FStar.List.fst(288,22-294,20); use=FStar.List.fst(288,22-294,20)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___222 @x0 @x2)))
             ;; def=FStar.List.fst(288,22-294,20); use=FStar.List.fst(288,22-294,20)
             (not
              ;; def=FStar.List.fst(288,22-294,20); use=FStar.List.fst(288,22-294,20)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___222 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.partition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___259 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.sortWith (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.sortWith@tok (Universe) Term)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(314,30-315,18); use=FStar.List.fst(315,8-315,18)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(314,30-315,18); use=FStar.List.fst(315,8-315,18)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374))
  :named non_total_function_typing_Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374))
; Encoding query formula : forall ('a: Type) (f: (_: 'a -> _: 'a -> FStar.All.ML Prims.int)) (_: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'a)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'a)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'a)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'a)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(Nil? _) /\ ~(Cons? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec sortWith’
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
       (HasType @x0 (Tm_type uu___259))
       (HasType @x1 (Non_total_Tm_arrow_72cecb36e971bc54211c72b37f6b7374 @x0))
       (HasType @x2 (Prims.list uu___259 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Pervasives.ex_post uu___259 (Prims.list uu___259 @x0)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(315,21-319,41)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(315,21-319,41)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(315,21-319,41)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Pervasives.ex_post uu___259 (Prims.list uu___259 @x0)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(315,21-319,41)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(315,21-319,41)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(315,21-319,41)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.List.fst(315,21-319,41); use=FStar.List.fst(315,21-319,41)
             (not
              ;; def=FStar.List.fst(315,21-319,41); use=FStar.List.fst(315,21-319,41)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___259 @x0 @x2)))
             ;; def=FStar.List.fst(315,21-319,41); use=FStar.List.fst(315,21-319,41)
             (not
              ;; def=FStar.List.fst(315,21-319,41); use=FStar.List.fst(315,21-319,41)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___259 @x0 @x2))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.sortWith, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
; universe local constant
(declare-fun uu___201 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun FStar.List.splitAt (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.List.splitAt@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall ('a: Type) (n: Prims.nat) (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;         {:pattern Prims.guard_free (k rb)}
;         k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;             {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         ~(n = 0 = true) ==>
;         (forall (b: Prims.bool).
;             (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                 (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;                     {:pattern Prims.guard_free (k rb)}
;                     k rb) ==>
;                 n = 0 == b ==>
;                 (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                     (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;                         {:pattern Prims.guard_free (k rb)}
;                         k rb) ==>
;                     (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                         (forall (rb: FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;                             {:pattern Prims.guard_free (k rb)}
;                             k rb) ==>
;                         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;                         (~(Nil? l) ==>
;                           (forall (b: 'a) (b: Prims.list 'a).
;                               (forall (k: FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                                   (forall (rb:
;                                       FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;                                       {:pattern Prims.guard_free (k rb)}
;                                       k rb) ==>
;                                   l == b :: b ==>
;                                   (forall (k:
;                                       FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                                       (forall (rb:
;                                           FStar.Pervasives.result (Prims.list 'a & Prims.list 'a)).
;                                           {:pattern Prims.guard_free (k rb)}
;                                           k rb) ==>
;                                       (forall (k:
;                                           FStar.Pervasives.ex_post (Prims.list 'a & Prims.list 'a)).
;                                           (forall (rb:
;                                               FStar.Pervasives.result (Prims.list 'a & Prims.list 'a
;                                                 )).
;                                               {:pattern Prims.guard_free (k rb)}
;                                               k rb) ==>
;                                           n - 1 >= 0)))
;                               <:
;                               Prims.prop)))))
;             <:
;             Prims.prop))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec splitAt’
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
       (HasType @x0 (Tm_type uu___201))
       (HasType @x1 Prims.nat)
       (HasType @x2 (Prims.list uu___201 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (FStar.Pervasives.ex_post
            uu___201
            (FStar.Pervasives.Native.tuple2
             uu___201
             uu___201
             (Prims.list uu___201 @x0)
             (Prims.list uu___201 @x0))))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(326,2-332,18)
          (forall ((@x4 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(326,2-332,18)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(326,2-332,18)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (FStar.Pervasives.ex_post
               uu___201
               (FStar.Pervasives.Native.tuple2
                uu___201
                uu___201
                (Prims.list uu___201 @x0)
                (Prims.list uu___201 @x0))))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
             (forall ((@x5 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4))
             ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(326,2-332,18)
             (not
              ;; def=FStar.List.fst(326,5-326,10); use=FStar.List.fst(326,5-326,10)
              (= (Prims.op_Equality Prims.int @x1 (BoxInt 0)) (BoxBool true))))
            ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(326,2-332,18)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 Prims.bool)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType
                    @x6
                    (FStar.Pervasives.ex_post
                     uu___201
                     (FStar.Pervasives.Native.tuple2
                      uu___201
                      uu___201
                      (Prims.list uu___201 @x0)
                      (Prims.list uu___201 @x0))))
                   ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
                   (forall ((@x7 Term))
                    (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                     (Valid
                      ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                      (ApplyTT @x6 @x7))
                     :pattern ((ApplyTT @x6 @x7))
                     :qid @query.7))
                   ;; def=FStar.List.fst(326,5-332,18); use=FStar.List.fst(326,5-332,18)
                   (= (Prims.op_Equality Prims.int @x1 (BoxInt 0)) @x5))
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType
                       @x7
                       (FStar.Pervasives.ex_post
                        uu___201
                        (FStar.Pervasives.Native.tuple2
                         uu___201
                         uu___201
                         (Prims.list uu___201 @x0)
                         (Prims.list uu___201 @x0))))
                      ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(326,2-332,18)
                      (forall ((@x8 Term))
                       (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(326,2-332,18)
                        (Valid
                         ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(326,2-332,18)
                         (ApplyTT @x7 @x8))
                        :pattern ((ApplyTT @x7 @x8))
                        :qid @query.9)))
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (FStar.Pervasives.ex_post
                           uu___201
                           (FStar.Pervasives.Native.tuple2
                            uu___201
                            uu___201
                            (Prims.list uu___201 @x0)
                            (Prims.list uu___201 @x0))))
                         ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
                         (forall ((@x9 Term))
                          (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                           (Valid
                            ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                            (ApplyTT @x8 @x9))
                           :pattern ((ApplyTT @x8 @x9))
                           :qid @query.11)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.List.fst(326,2-332,18)
                        (and
                         (implies
                          ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                          (and
                           ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                           (not
                            ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                            (BoxBool_proj_0 (Prims.uu___is_Nil uu___201 @x0 @x2)))
                           ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                           (not
                            ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                            (BoxBool_proj_0 (Prims.uu___is_Cons uu___201 @x0 @x2))))
                          label_1)
                         (implies
                          ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(326,2-332,18)
                          (not
                           ;; def=FStar.List.fst(325,18-325,19); use=FStar.List.fst(328,10-328,11)
                           (BoxBool_proj_0 (Prims.uu___is_Nil uu___201 @x0 @x2)))
                          ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(326,2-332,18)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 @x0)
                             ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(326,2-332,18)
                             (forall ((@x10 Term))
                              (! (implies
                                (HasType @x10 (Prims.list uu___201 @x0))
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x11
                                     (FStar.Pervasives.ex_post
                                      uu___201
                                      (FStar.Pervasives.Native.tuple2
                                       uu___201
                                       uu___201
                                       (Prims.list uu___201 @x0)
                                       (Prims.list uu___201 @x0))))
                                    ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
                                    (forall ((@x12 Term))
                                     (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                      (Valid
                                       ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                       (ApplyTT @x11 @x12))
                                      :pattern ((ApplyTT @x11 @x12))
                                      :qid @query.15))
                                    ;; def=FStar.List.fst(325,18-330,14); use=FStar.List.fst(328,10-330,14)
                                    (= @x2 (Prims.Cons uu___201 @x0 @x9 @x10)))
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x12
                                        (FStar.Pervasives.ex_post
                                         uu___201
                                         (FStar.Pervasives.Native.tuple2
                                          uu___201
                                          uu___201
                                          (Prims.list uu___201 @x0)
                                          (Prims.list uu___201 @x0))))
                                       ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
                                       (forall ((@x13 Term))
                                        (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                         (Valid
                                          ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                          (ApplyTT @x12 @x13))
                                         :pattern ((ApplyTT @x12 @x13))
                                         :qid @query.17)))
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x13
                                           (FStar.Pervasives.ex_post
                                            uu___201
                                            (FStar.Pervasives.Native.tuple2
                                             uu___201
                                             uu___201
                                             (Prims.list uu___201 @x0)
                                             (Prims.list uu___201 @x0))))
                                          ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(326,2-332,18)
                                          (forall ((@x14 Term))
                                           (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                            (Valid
                                             ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(326,2-332,18)
                                             (ApplyTT @x13 @x14))
                                            :pattern ((ApplyTT @x13 @x14))
                                            :qid @query.19)))
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.List.fst(331,29-331,36)
                                         (or
                                          label_2
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.List.fst(331,29-331,36)
                                          (>=
                                           (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1)))
                                           (BoxInt_proj_0 (BoxInt 0)))))
                                        :qid @query.18)))
                                     :qid @query.16)))
                                  :qid @query.14)))
                               :qid @query.13)))
                            :qid @query.12)))))
                       :qid @query.10)))
                    :qid @query.8)))
                 :qid @query.6)))
              :qid @query.5)))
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

; QUERY ID: (FStar.List.splitAt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___181 () Universe)
; universe local constant
(declare-fun uu___182 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(337,18-337,38); use=FStar.List.fst(337,18-337,38)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.List.fst(337,18-337,38); use=FStar.List.fst(337,18-337,38)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc))
  :named non_total_function_typing_Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc))
; Encoding query formula : forall ('a: Type)
;   ('b: Type)
;   (f: (_: 'a -> FStar.All.ML (FStar.Pervasives.Native.option 'b)))
;   (l: Prims.list 'a)
;   (acc: Prims.list 'b)
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;     (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;         (forall (rb: FStar.Pervasives.result (Prims.list 'b)). {:pattern Prims.guard_free (k rb)}
;             k rb) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (~(Nil? l) ==>
;           (forall (b: 'a) (b: Prims.list 'a).
;               (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                   (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                       {:pattern Prims.guard_free (k rb)}
;                       k rb) ==>
;                   l == b :: b ==>
;                   (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                       (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                           {:pattern Prims.guard_free (k rb)}
;                           k rb) ==>
;                       (forall (r: FStar.Pervasives.result (FStar.Pervasives.Native.option 'b)).
;                           (match r with
;                             | FStar.Pervasives.V ra1 ->
;                               forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                                 (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                                     {:pattern Prims.guard_free (k rb)}
;                                     k rb) ==>
;                                 (forall (k: FStar.Pervasives.ex_post (Prims.list 'b)).
;                                     (forall (rb: FStar.Pervasives.result (Prims.list 'b)).
;                                         {:pattern Prims.guard_free (k rb)}
;                                         k rb) ==>
;                                     ~(Some? ra1) /\ ~(None? ra1) ==> Prims.l_False)
;                             | FStar.Pervasives.E _ -> Prims.l_True
;                             | FStar.Pervasives.Err _ -> Prims.l_True)
;                           <:
;                           Prims.prop)))
;               <:
;               Prims.prop)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let filter_map’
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
       (HasType @x0 (Tm_type uu___181))
       (HasType @x1 (Tm_type uu___182))
       (HasType @x2 (Non_total_Tm_arrow_273f23b568cef95635073378bca10ddc @x0 @x1))
       (HasType @x3 (Prims.list uu___181 @x0))
       (HasType @x4 (Prims.list uu___182 @x1))
       (HasType @x5 (Prims.list uu___181 @x0)))
      ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(339,4-347,33)
          (forall ((@x7 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(339,4-347,33)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(339,4-347,33)
             (ApplyTT @x6 @x7))
            :pattern ((ApplyTT @x6 @x7))
            :qid @query.2)))
         ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(339,4-347,33)
             (forall ((@x8 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                (ApplyTT @x7 @x8))
               :pattern ((ApplyTT @x7 @x8))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.List.fst(339,4-347,33)
            (and
             (implies
              ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
              (and
               ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
               (not
                ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
                (BoxBool_proj_0 (Prims.uu___is_Nil uu___181 @x0 @x5)))
               ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
               (not
                ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
                (BoxBool_proj_0 (Prims.uu___is_Cons uu___181 @x0 @x5))))
              label_1)
             (implies
              ;; def=FStar.Pervasives.fsti(410,19-410,21); use=FStar.List.fst(339,4-347,33)
              (not
               ;; def=FStar.List.fst(338,40-338,41); use=FStar.List.fst(339,10-339,11)
               (BoxBool_proj_0 (Prims.uu___is_Nil uu___181 @x0 @x5)))
              ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(339,4-347,33)
              (forall ((@x8 Term))
               (! (implies
                 (HasType @x8 @x0)
                 ;; def=FStar.Pervasives.fsti(424,73-424,96); use=FStar.List.fst(339,4-347,33)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 (Prims.list uu___181 @x0))
                    ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
                        ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(339,4-347,33)
                        (forall ((@x11 Term))
                         (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                          (Valid
                           ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                           (ApplyTT @x10 @x11))
                          :pattern ((ApplyTT @x10 @x11))
                          :qid @query.8))
                        ;; def=FStar.List.fst(338,40-342,14); use=FStar.List.fst(339,10-342,14)
                        (= @x5 (Prims.Cons uu___181 @x0 @x8 @x9)))
                       ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x11
                            (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
                           ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(339,4-347,33)
                           (forall ((@x12 Term))
                            (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                             (Valid
                              ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                              (ApplyTT @x11 @x12))
                             :pattern ((ApplyTT @x11 @x12))
                             :qid @query.10)))
                          ;; def=FStar.All.fsti(48,49-48,73); use=FStar.List.fst(343,14-343,15)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType
                              @x12
                              (FStar.Pervasives.result
                               uu___182
                               (FStar.Pervasives.Native.option uu___182 @x1)))
                             (let ((@lb13 @x12))
                              (ite
                               (is-FStar.Pervasives.V @lb13)
                               ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x14
                                    (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
                                   ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(339,4-347,33)
                                   (forall ((@x15 Term))
                                    (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(339,4-347,33)
                                     (Valid
                                      ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(339,4-347,33)
                                      (ApplyTT @x14 @x15))
                                     :pattern ((ApplyTT @x14 @x15))
                                     :qid @query.13)))
                                  ;; def=FStar.List.fst(337,68-349,21); use=FStar.List.fst(337,68-349,21)
                                  (forall ((@x15 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x15
                                       (FStar.Pervasives.ex_post uu___182 (Prims.list uu___182 @x1)))
                                      ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(339,4-347,33)
                                      (forall ((@x16 Term))
                                       (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                                        (Valid
                                         ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(339,4-347,33)
                                         (ApplyTT @x15 @x16))
                                        :pattern ((ApplyTT @x15 @x16))
                                        :qid @query.15))
                                      ;; def=FStar.List.fst(343,14-343,18); use=FStar.List.fst(343,14-343,18)
                                      (not
                                       ;; def=FStar.List.fst(343,14-343,18); use=FStar.List.fst(343,14-343,18)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_Some
                                         uu___182
                                         @x1
                                         (FStar.Pervasives.V_@v @lb13))))
                                      ;; def=FStar.List.fst(343,14-343,18); use=FStar.List.fst(343,14-343,18)
                                      (not
                                       ;; def=FStar.List.fst(343,14-343,18); use=FStar.List.fst(343,14-343,18)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_None
                                         uu___182
                                         @x1
                                         (FStar.Pervasives.V_@v @lb13)))))
                                     label_2)
                                    :qid @query.14)))
                                 :qid @query.12))
                               (implies
                                (and
                                 (not (is-FStar.Pervasives.E @lb13))
                                 (not (is-FStar.Pervasives.Err @lb13)))
                                Unreachable))))
                            :qid @query.11)))
                         :qid @query.9)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))))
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

; QUERY ID: (FStar.List.filter_map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___27 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.fst(355,21-356,11); use=FStar.List.fst(356,4-356,11)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.fst(355,21-356,11); use=FStar.List.fst(356,4-356,11)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
  :named non_total_function_typing_Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef))
; Encoding query formula : forall ('a: Type)
;   (f: (_: 'a -> FStar.All.ML Prims.bool))
;   (l: Prims.list 'a)
;   (l: Prims.list 'a)
;   (i: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (k: FStar.Pervasives.ex_post Prims.int).
;     (forall (rb: FStar.Pervasives.result Prims.int). {:pattern Prims.guard_free (k rb)} k rb) ==>
;     (forall (k: FStar.Pervasives.ex_post Prims.int).
;         (forall (rb: FStar.Pervasives.result Prims.int). {:pattern Prims.guard_free (k rb)} k rb) ==>
;         ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let index’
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
       (HasType @x0 (Tm_type uu___27))
       (HasType @x1 (Non_total_Tm_arrow_0d289de410b52ffe1685b4a4948c12ef @x0))
       (HasType @x2 (Prims.list uu___27 @x0))
       (HasType @x3 (Prims.list uu___27 @x0))
       (HasType @x4 Prims.int))
      ;; def=FStar.List.fst(356,15-367,11); use=FStar.List.fst(356,15-367,11)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.ex_post U_zero Prims.int))
          ;; def=FStar.Pervasives.fsti(416,4-416,76); use=FStar.List.fst(358,4-365,26)
          (forall ((@x6 Term))
           (! ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(358,4-365,26)
            (Valid
             ;; def=FStar.Pervasives.fsti(416,71-416,75); use=FStar.List.fst(358,4-365,26)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         ;; def=FStar.List.fst(356,15-367,11); use=FStar.List.fst(356,15-367,11)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.Pervasives.ex_post U_zero Prims.int))
             ;; def=FStar.Pervasives.fsti(400,4-400,73); use=FStar.List.fst(358,4-365,26)
             (forall ((@x7 Term))
              (! ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(358,4-365,26)
               (Valid
                ;; def=FStar.Pervasives.fsti(400,68-400,72); use=FStar.List.fst(358,4-365,26)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4))
             ;; def=FStar.List.fst(357,16-357,17); use=FStar.List.fst(358,10-358,11)
             (not
              ;; def=FStar.List.fst(357,16-357,17); use=FStar.List.fst(358,10-358,11)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___27 @x0 @x3)))
             ;; def=FStar.List.fst(357,16-357,17); use=FStar.List.fst(358,10-358,11)
             (not
              ;; def=FStar.List.fst(357,16-357,17); use=FStar.List.fst(358,10-358,11)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___27 @x0 @x3))))
            label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.index, 1)
; STATUS: unsat
