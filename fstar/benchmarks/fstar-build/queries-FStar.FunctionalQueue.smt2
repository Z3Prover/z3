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

(declare-fun FStar.List.Tot.Base.isEmpty (Universe Term Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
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
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Equation for FStar.List.Tot.Base.isEmpty
;;; Fact-ids: Name FStar.List.Tot.Base.isEmpty; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(32,4-32,11); use=FStar.List.Tot.Base.fst(32,4-32,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.isEmpty @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Nil @lb3) (BoxBool true) (BoxBool false))))
    :pattern ((FStar.List.Tot.Base.isEmpty @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.isEmpty))
  :named equation_FStar.List.Tot.Base.isEmpty))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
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
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.List.Tot.Base.isEmpty; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(32,4-32,11); use=FStar.List.Tot.Base.fst(32,4-32,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.isEmpty @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.isEmpty @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.isEmpty))
  :named typing_FStar.List.Tot.Base.isEmpty))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___7 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst ([], [])) ==>
;   FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd ([], []))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let empty’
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
       (HasType @x0 (Tm_type uu___7))
       ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(39,15-39,17)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         uu___7
         @x0
         (FStar.Pervasives.Native.fst
          uu___7
          uu___7
          (Prims.list uu___7 @x0)
          (Prims.list uu___7 @x0)
          (FStar.Pervasives.Native.Mktuple2
           uu___7
           uu___7
           (Prims.list uu___7 @x0)
           (Prims.list uu___7 @x0)
           (Prims.Nil uu___7 @x0)
           (Prims.Nil uu___7 @x0))))))
      ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(39,15-39,17)
      (or
       label_1
       ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(39,15-39,17)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         uu___7
         @x0
         (FStar.Pervasives.Native.snd
          uu___7
          uu___7
          (Prims.list uu___7 @x0)
          (Prims.list uu___7 @x0)
          (FStar.Pervasives.Native.Mktuple2
           uu___7
           uu___7
           (Prims.list uu___7 @x0)
           (Prims.list uu___7 @x0)
           (Prims.Nil uu___7 @x0)
           (Prims.Nil uu___7 @x0)))))))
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

; QUERY ID: (FStar.FunctionalQueue.empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.queue (Universe Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 (Universe Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Equation for FStar.FunctionalQueue.queue
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,5-37,10); use=FStar.FunctionalQueue.fst(37,5-37,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.FunctionalQueue.queue @u0 @x1) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1))
    :pattern ((FStar.FunctionalQueue.queue @u0 @x1))
    :qid equation_FStar.FunctionalQueue.queue))
  :named equation_FStar.FunctionalQueue.queue))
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
; haseq for Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1)))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1))))
    :qid haseqTm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named haseqTm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2 @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3)))
      ;; def=FStar.FunctionalQueue.fst(37,35-37,74); use=FStar.FunctionalQueue.fst(37,35-37,74)
      (implies
       ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(37,35-37,52)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         @u2
         @x3
         (FStar.Pervasives.Native.fst @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x1)))
       ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(37,57-37,74)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         @u2
         @x3
         (FStar.Pervasives.Native.snd @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named refinement_interpretation_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named refinement_kinding_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,5-37,10); use=FStar.FunctionalQueue.fst(37,5-37,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.FunctionalQueue.queue @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.FunctionalQueue.queue @u0 @x1))
    :qid typing_FStar.FunctionalQueue.queue))
  :named typing_FStar.FunctionalQueue.queue))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___12 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.FunctionalQueue.queue a)).
;     (forall (x: FStar.FunctionalQueue.queue a). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Nil? l) ==>
;     (forall (b: Prims.list a).
;         l == b ==>
;         FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst (l, [])) ==>
;         FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd (l, [])))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let queue_of_list’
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
      (and (HasType @x0 (Tm_type uu___12)) (HasType @x1 (Prims.list uu___12 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post uu___12 (FStar.FunctionalQueue.queue uu___12 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.FunctionalQueue.fst(49,6-51,20)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(49,6-51,20)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(49,6-51,20)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(49,6-51,20)
          (not
           ;; def=FStar.FunctionalQueue.fst(48,21-48,22); use=FStar.FunctionalQueue.fst(49,12-49,13)
           (BoxBool_proj_0 (Prims.uu___is_Nil uu___12 @x0 @x1))))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(49,6-51,20)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.list uu___12 @x0))
             ;; def=FStar.FunctionalQueue.fst(48,21-51,11); use=FStar.FunctionalQueue.fst(49,12-51,11)
             (= @x1 @x3)
             ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(51,15-51,16)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.isEmpty
               uu___12
               @x0
               (FStar.Pervasives.Native.fst
                uu___12
                uu___12
                (Prims.list uu___12 @x0)
                (Prims.list uu___12 @x0)
                (FStar.Pervasives.Native.Mktuple2
                 uu___12
                 uu___12
                 (Prims.list uu___12 @x0)
                 (Prims.list uu___12 @x0)
                 @x1
                 (Prims.Nil uu___12 @x0))))))
            ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(51,15-51,16)
            (or
             label_1
             ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(51,15-51,16)
             (BoxBool_proj_0
              (FStar.List.Tot.Base.isEmpty
               uu___12
               @x0
               (FStar.Pervasives.Native.snd
                uu___12
                uu___12
                (Prims.list uu___12 @x0)
                (Prims.list uu___12 @x0)
                (FStar.Pervasives.Native.Mktuple2
                 uu___12
                 uu___12
                 (Prims.list uu___12 @x0)
                 (Prims.list uu___12 @x0)
                 @x1
                 (Prims.Nil uu___12 @x0)))))))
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

; QUERY ID: (FStar.FunctionalQueue.queue_of_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.equal (Universe Term Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue_to_list (Universe Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue_to_seq (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.index.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.rev (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.rev_acc (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.rev_acc.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.op_At_Bar (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.seq_of_list (Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_b21f98b6ca50013c6e539e770c013c08 (Universe Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
(declare-fun Tm_refine_f3a1334d3b10190c1395939660b6a4d8 (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.index.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.index.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.FunctionalQueue.equal
;;; Fact-ids: Name FStar.FunctionalQueue.equal; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(59,4-59,9); use=FStar.FunctionalQueue.fst(59,4-59,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)
     (Prims.eq2
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid equation_FStar.FunctionalQueue.equal))
  :named equation_FStar.FunctionalQueue.equal))
; Equation for FStar.FunctionalQueue.queue_to_list
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(42,4-42,17); use=FStar.FunctionalQueue.fst(42,4-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2)
     (let
       ((@lb3 (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)))
      (ite
       (is-Prims.Nil @lb3)
       (Prims.Nil @u0 @x1)
       (FStar.List.Tot.Base.op_At
        @u0
        @x1
        (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)
        (FStar.List.Tot.Base.rev
         @u0
         @x1
         (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2))))))
    :pattern ((FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_to_list))
  :named equation_FStar.FunctionalQueue.queue_to_list))
; Equation for FStar.FunctionalQueue.queue_to_seq
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(53,4-53,16); use=FStar.FunctionalQueue.fst(53,4-53,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
     (FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_to_seq))
  :named equation_FStar.FunctionalQueue.queue_to_seq))
; Equation for FStar.List.Tot.Base.hd
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.hd @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@hd @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.hd))
  :named equation_FStar.List.Tot.Base.hd))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
; Equation for FStar.List.Tot.Base.rev
;;; Fact-ids: Name FStar.List.Tot.Base.rev; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(115,4-115,7); use=FStar.List.Tot.Base.fst(115,4-115,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.rev @u0 @x1 @x2)
     (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.rev))
  :named equation_FStar.List.Tot.Base.rev))
; Equation for FStar.List.Tot.Base.tail
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.tail @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@tl @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tail))
  :named equation_FStar.List.Tot.Base.tail))
; Equation for FStar.List.Tot.Base.tl
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.List.Tot.Base.tl @u0 @x1 @x2) (FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tl))
  :named equation_FStar.List.Tot.Base.tl))
; Equation for FStar.Seq.Base.op_At_Bar
;;; Fact-ids: Name FStar.Seq.Base.op_At_Bar; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(62,4-62,13); use=FStar.Seq.Base.fsti(62,4-62,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3) (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.op_At_Bar))
  :named equation_FStar.Seq.Base.op_At_Bar))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.index
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3)))
     (=
      (FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 (Prims.op_Equality Prims.int @x4 (BoxInt 0))))
       (ite
        (= @lb5 (BoxBool true))
        (FStar.List.Tot.Base.hd @u1 @x2 @x3)
        (FStar.List.Tot.Base.index.fuel_instrumented
         @u0
         @u1
         @x2
         (FStar.List.Tot.Base.tl @u1 @x2 @x3)
         (Prims.op_Subtraction @x4 (BoxInt 1)))))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.index.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.index.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.rev_acc
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (FStar.List.Tot.Base.rev_acc.fuel_instrumented
          @u0
          @u1
          @x2
          (Prims.Cons_@tl @lb5)
          (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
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
; haseq for Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2))))
    :qid haseqTm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named haseqTm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_b21f98b6ca50013c6e539e770c013c08
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2))))
    :qid haseqTm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named haseqTm_refine_b21f98b6ca50013c6e539e770c013c08))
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
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
; haseq for Tm_refine_f3a1334d3b10190c1395939660b6a4d8
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2))))
    :qid haseqTm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named haseqTm_refine_f3a1334d3b10190c1395939660b6a4d8))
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
; Lemma: FStar.List.Tot.Properties.append_l_nil
;;; Fact-ids: Name FStar.List.Tot.Properties.append_l_nil; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.List.Tot.Properties.fsti(123,17-123,28)
     (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)) @x2))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :qid lemma_FStar.List.Tot.Properties.append_l_nil))
  :named lemma_FStar.List.Tot.Properties.append_l_nil))
; Lemma: FStar.List.Tot.Properties.append_length
;;; Fact-ids: Name FStar.List.Tot.Properties.append_length; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=FStar.List.Tot.Properties.fsti(139,17-139,57)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      (Prims.op_Addition
       (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x2)
       (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3))))
    :pattern
     ((FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.List.Tot.Properties.append_length))
  :named lemma_FStar.List.Tot.Properties.append_length))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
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
; Lemma: FStar.Seq.Base.lemma_seq_of_list_cons
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_of_list_cons; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(82,11-82,60); use=FStar.Seq.Base.fsti(82,11-82,60)
     (=
      (FStar.Seq.Base.seq_of_list @u0 @x1 (Prims.Cons @u0 @x1 @x2 @x3))
      (FStar.Seq.Base.op_At_Bar
       @u0
       @x1
       (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2)
       (FStar.Seq.Base.seq_of_list @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 (Prims.Cons @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_seq_of_list_cons))
  :named lemma_FStar.Seq.Base.lemma_seq_of_list_cons))
; Lemma: FStar.Seq.Properties.lemma_seq_of_list_index
;;; Fact-ids: Name FStar.Seq.Properties.lemma_seq_of_list_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(633,19-633,66); use=FStar.Seq.Properties.fsti(633,19-633,66)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2) @x3)
      (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2) @x3))
    :qid lemma_FStar.Seq.Properties.lemma_seq_of_list_index))
  :named lemma_FStar.Seq.Properties.lemma_seq_of_list_index))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Properties.fsti(42,49-42,61); use=FStar.List.Tot.Properties.fsti(42,49-42,61)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_interpretation_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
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
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(30,52-30,77); use=FStar.Seq.Base.fsti(30,52-30,77)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named refinement_interpretation_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement_interpretation
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(90,36-90,48); use=FStar.List.Tot.Base.fst(90,36-90,48)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named refinement_interpretation_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named refinement_kinding_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3)))
     (HasType (FStar.List.Tot.Base.index.fuel_instrumented @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.rev_acc.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.equal; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(59,4-59,9); use=FStar.FunctionalQueue.fst(59,4-59,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.FunctionalQueue.equal))
  :named typing_FStar.FunctionalQueue.equal))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(42,4-42,17); use=FStar.FunctionalQueue.fst(42,4-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_to_list))
  :named typing_FStar.FunctionalQueue.queue_to_list))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(53,4-53,16); use=FStar.FunctionalQueue.fst(53,4-53,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_to_seq))
  :named typing_FStar.FunctionalQueue.queue_to_seq))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.hd @u0 @x1 @x2) @x1))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.hd))
  :named typing_FStar.List.Tot.Base.hd))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.op_At))
  :named typing_FStar.List.Tot.Base.op_At))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.rev; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(115,4-115,7); use=FStar.List.Tot.Base.fst(115,4-115,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.rev @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.rev))
  :named typing_FStar.List.Tot.Base.rev))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.rev_acc))
  :named typing_FStar.List.Tot.Base.rev_acc))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tail @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tail))
  :named typing_FStar.List.Tot.Base.tail))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tl))
  :named typing_FStar.List.Tot.Base.tl))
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
;;; Fact-ids: Name FStar.Seq.Base.op_At_Bar; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(62,4-62,13); use=FStar.Seq.Base.fsti(62,4-62,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.op_At_Bar))
  :named typing_FStar.Seq.Base.op_At_Bar))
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
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,4-30,15); use=FStar.Seq.Base.fsti(30,4-30,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType
      (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)
      (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.seq_of_list))
  :named typing_FStar.Seq.Base.seq_of_list))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
(declare-fun uu___68 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (q1: FStar.FunctionalQueue.queue _) (q2: FStar.FunctionalQueue.queue _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Base.equal (FStar.FunctionalQueue.queue_to_seq q1)
;       (FStar.FunctionalQueue.queue_to_seq q2) /\
;     (forall (pure_result: Prims.unit). FStar.FunctionalQueue.equal q1 q2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_eq_intro’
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
       (HasType @x1 (FStar.FunctionalQueue.queue uu___68 @x0))
       (HasType @x2 (FStar.FunctionalQueue.queue uu___68 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,30-61,32)
          (Valid
           ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,30-61,32)
           (FStar.Seq.Base.equal
            uu___68
            @x0
            (FStar.FunctionalQueue.queue_to_seq uu___68 @x0 @x1)
            (FStar.FunctionalQueue.queue_to_seq uu___68 @x0 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(61,30-61,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,30-61,32)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,30-61,32)
               (Valid
                ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,30-61,32)
                (FStar.FunctionalQueue.equal uu___68 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(61,30-61,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(61,30-61,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(61,30-61,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(61,30-61,32)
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

; QUERY ID: (FStar.FunctionalQueue.lemma_eq_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.FunctionalQueue.lemma_eq_intro
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_eq_intro; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1))
      ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,4-61,18)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,4-61,18)
       (FStar.Seq.Base.equal
        @u0
        @x1
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3))))
     ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,4-61,18)
     (Valid
      ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,4-61,18)
      (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.FunctionalQueue.lemma_eq_intro))
  :named lemma_FStar.FunctionalQueue.lemma_eq_intro))
(push) ;; push{1
; universe local constant
(declare-fun uu___69 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Type) (q1: FStar.FunctionalQueue.queue _) (q2: FStar.FunctionalQueue.queue _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.FunctionalQueue.equal q1 q2 /\
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_seq q1 == FStar.FunctionalQueue.queue_to_seq q2 ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_eq_elim’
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
       (HasType @x0 (Tm_type uu___69))
       (HasType @x1 (FStar.FunctionalQueue.queue uu___69 @x0))
       (HasType @x2 (FStar.FunctionalQueue.queue uu___69 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,29-63,31)
          (Valid
           ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,29-63,31)
           (FStar.FunctionalQueue.equal uu___69 @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(63,29-63,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fsti(43,11-43,45); use=FStar.FunctionalQueue.fst(63,29-63,31)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fsti(43,11-43,45); use=FStar.FunctionalQueue.fst(63,29-63,31)
               (=
                (FStar.FunctionalQueue.queue_to_seq uu___69 @x0 @x1)
                (FStar.FunctionalQueue.queue_to_seq uu___69 @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(63,29-63,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(63,29-63,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(63,29-63,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(63,29-63,31)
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

; QUERY ID: (FStar.FunctionalQueue.lemma_eq_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.empty (Universe Term) Term)
(declare-fun FStar.FunctionalQueue.queue_of_list (Universe Term Term) Term)
; Equation for FStar.FunctionalQueue.empty
;;; Fact-ids: Name FStar.FunctionalQueue.empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(39,4-39,9); use=FStar.FunctionalQueue.fst(39,4-39,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.FunctionalQueue.empty @u0 @x1)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (Prims.list @u0 @x1)
      (Prims.list @u0 @x1)
      (Prims.Nil @u0 @x1)
      (Prims.Nil @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.empty @u0 @x1))
    :qid equation_FStar.FunctionalQueue.empty))
  :named equation_FStar.FunctionalQueue.empty))
; Equation for FStar.FunctionalQueue.queue_of_list
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(48,4-48,17); use=FStar.FunctionalQueue.fst(48,4-48,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (is-Prims.Nil @lb3)
       (FStar.FunctionalQueue.empty @u0 @x1)
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        @x2
        (Prims.Nil @u0 @x1)))))
    :pattern ((FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_of_list))
  :named equation_FStar.FunctionalQueue.queue_of_list))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(39,4-39,9); use=FStar.FunctionalQueue.fst(39,4-39,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.FunctionalQueue.empty @u0 @x1) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.empty @u0 @x1))
    :qid typing_FStar.FunctionalQueue.empty))
  :named typing_FStar.FunctionalQueue.empty))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(48,4-48,17); use=FStar.FunctionalQueue.fst(48,4-48,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType
      (FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_of_list))
  :named typing_FStar.FunctionalQueue.queue_of_list))
(push) ;; push{1
; universe local constant
(declare-fun uu___79 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_list (FStar.FunctionalQueue.queue_of_list l) == l ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? l) ==>
;           (forall (b: Prims.list a).
;               l == b ==> (forall (pure_result: Prims.unit). l @ [] == l ==> k pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_list_queue_bij’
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
      (and (HasType @x0 (Tm_type uu___79)) (HasType @x1 (Prims.list uu___79 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(67,6-69,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(66,12-66,50); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(66,12-66,50); use=FStar.FunctionalQueue.fst(67,6-69,29)
               (=
                (FStar.FunctionalQueue.queue_to_list
                 uu___79
                 @x0
                 (FStar.FunctionalQueue.queue_of_list uu___79 @x0 @x1))
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(67,6-69,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(67,6-69,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(67,6-69,29)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(67,6-69,29)
             (forall ((@x4 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(67,6-69,29)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(67,6-69,29)
                 (ApplyTT @x2 @x4))
                ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(67,6-69,29)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(67,6-69,29)
                 (ApplyTT @x3 @x4)))
               :weight 0
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(67,6-69,29)
            (and
             (implies
              ;; def=FStar.FunctionalQueue.fst(65,36-68,10); use=FStar.FunctionalQueue.fst(67,12-68,10)
              (= @x1 (Prims.Nil uu___79 @x0))
              ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(67,6-69,29)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(67,6-69,29)
                  (ApplyTT @x3 @x4)))
                :qid @query.5)))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (not
               ;; def=FStar.FunctionalQueue.fst(65,36-65,37); use=FStar.FunctionalQueue.fst(67,12-67,13)
               (BoxBool_proj_0 (Prims.uu___is_Nil uu___79 @x0 @x1)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(67,6-69,29)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Prims.list uu___79 @x0))
                  ;; def=FStar.FunctionalQueue.fst(65,36-69,9); use=FStar.FunctionalQueue.fst(67,12-69,9)
                  (= @x1 @x4))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(69,15-69,27)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.FunctionalQueue.fst(69,15-69,27)
                     (= (FStar.List.Tot.Base.op_At uu___79 @x0 @x1 (Prims.Nil uu___79 @x0)) @x1))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(69,15-69,27)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(69,15-69,27)
                     (ApplyTT @x3 @x5)))
                   :qid @query.7)))
                :qid @query.6)))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_list_queue_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.FunctionalQueue.lemma_eq_elim
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_eq_elim; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1))
      ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,4-63,17)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,4-63,17)
       (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.FunctionalQueue.fsti(43,11-43,45); use=FStar.FunctionalQueue.fst(63,4-63,17)
     (=
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.FunctionalQueue.lemma_eq_elim))
  :named lemma_FStar.FunctionalQueue.lemma_eq_elim))
(push) ;; push{1
; universe local constant
(declare-fun uu___108 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.equal (FStar.FunctionalQueue.queue_of_list (FStar.FunctionalQueue.queue_to_list
;                   q))
;           q ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (FStar.Pervasives.Native.fst q == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? (FStar.Pervasives.Native.fst q)) ==>
;           (forall (b: Prims.list a).
;               FStar.Pervasives.Native.fst q == b ==>
;               (forall (pure_result: Prims.unit).
;                   (b @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q)) @ [] ==
;                   b @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) ==>
;                   k pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_queue_list_bij’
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
      (and (HasType @x0 (Tm_type uu___108)) (HasType @x1 (FStar.FunctionalQueue.queue uu___108 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(73,6-77,9)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(72,12-72,55); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(72,12-72,55); use=FStar.FunctionalQueue.fst(73,6-77,9)
               (Valid
                ;; def=FStar.FunctionalQueue.fst(72,12-72,55); use=FStar.FunctionalQueue.fst(73,6-77,9)
                (FStar.FunctionalQueue.equal
                 uu___108
                 @x0
                 (FStar.FunctionalQueue.queue_of_list
                  uu___108
                  @x0
                  (FStar.FunctionalQueue.queue_to_list uu___108 @x0 @x1))
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(73,6-77,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(73,6-77,9)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(73,6-77,9)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(73,6-77,9)
             (forall ((@x4 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(73,6-77,9)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(73,6-77,9)
                 (ApplyTT @x2 @x4))
                ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(73,6-77,9)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(73,6-77,9)
                 (ApplyTT @x3 @x4)))
               :weight 0
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(73,6-77,9)
            (and
             (implies
              ;; def=FStar.FunctionalQueue.fst(73,12-74,10); use=FStar.FunctionalQueue.fst(73,12-74,10)
              (=
               (FStar.Pervasives.Native.fst
                uu___108
                uu___108
                (Prims.list uu___108 @x0)
                (Prims.list uu___108 @x0)
                @x1)
               (Prims.Nil uu___108 @x0))
              ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(73,6-77,9)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(73,6-77,9)
                  (ApplyTT @x3 @x4)))
                :qid @query.5)))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (not
               ;; def=FStar.FunctionalQueue.fst(73,12-73,17); use=FStar.FunctionalQueue.fst(73,12-73,17)
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___108
                 @x0
                 (FStar.Pervasives.Native.fst
                  uu___108
                  uu___108
                  (Prims.list uu___108 @x0)
                  (Prims.list uu___108 @x0)
                  @x1))))
              ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(73,6-77,9)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (Prims.list uu___108 @x0))
                  ;; def=FStar.FunctionalQueue.fst(73,12-75,9); use=FStar.FunctionalQueue.fst(73,12-75,9)
                  (=
                   (FStar.Pervasives.Native.fst
                    uu___108
                    uu___108
                    (Prims.list uu___108 @x0)
                    (Prims.list uu___108 @x0)
                    @x1)
                   @x4))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(76,14-76,26)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.FunctionalQueue.fst(76,14-76,26)
                     (=
                      (FStar.List.Tot.Base.op_At
                       uu___108
                       @x0
                       (FStar.List.Tot.Base.append
                        uu___108
                        @x0
                        @x4
                        (FStar.List.Tot.Base.rev
                         uu___108
                         @x0
                         (FStar.Pervasives.Native.snd
                          uu___108
                          uu___108
                          (Prims.list uu___108 @x0)
                          (Prims.list uu___108 @x0)
                          @x1)))
                       (Prims.Nil uu___108 @x0))
                      (FStar.List.Tot.Base.append
                       uu___108
                       @x0
                       @x4
                       (FStar.List.Tot.Base.rev
                        uu___108
                        @x0
                        (FStar.Pervasives.Native.snd
                         uu___108
                         uu___108
                         (Prims.list uu___108 @x0)
                         (Prims.list uu___108 @x0)
                         @x1)))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(76,14-76,26)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(76,14-76,26)
                     (ApplyTT @x3 @x5)))
                   :qid @query.7)))
                :qid @query.6)))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_queue_list_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.queue_of_seq (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq_to_list (Universe Term Term) Term)
(declare-fun Tm_refine_97286b406018c8659cdb053df840f284 (Universe Term Term) Term)
; Equation for FStar.FunctionalQueue.queue_of_seq
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(56,4-56,16); use=FStar.FunctionalQueue.fst(56,4-56,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2)
     (FStar.FunctionalQueue.queue_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_of_seq))
  :named equation_FStar.FunctionalQueue.queue_of_seq))
; haseq for Tm_refine_97286b406018c8659cdb053df840f284
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2))))
    :qid haseqTm_refine_97286b406018c8659cdb053df840f284))
  :named haseqTm_refine_97286b406018c8659cdb053df840f284))
; Lemma: FStar.Seq.Base.lemma_seq_of_seq_to_list
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_of_seq_to_list; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(70,11-70,43); use=FStar.Seq.Base.fsti(70,11-70,43)
     (= (FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Base.lemma_seq_of_seq_to_list))
  :named lemma_FStar.Seq.Base.lemma_seq_of_seq_to_list))
; Lemma: FStar.Seq.Base.lemma_seq_to_seq_of_list
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_to_seq_of_list; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(76,11-76,43); use=FStar.Seq.Base.fsti(76,11-76,43)
     (= (FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Base.lemma_seq_to_seq_of_list))
  :named lemma_FStar.Seq.Base.lemma_seq_to_seq_of_list))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97286b406018c8659cdb053df840f284 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(28,52-28,77); use=FStar.Seq.Base.fsti(28,52-28,77)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x1) (FStar.Seq.Base.length @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_97286b406018c8659cdb053df840f284 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_97286b406018c8659cdb053df840f284))
  :named refinement_interpretation_Tm_refine_97286b406018c8659cdb053df840f284))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_97286b406018c8659cdb053df840f284))
  :named refinement_kinding_Tm_refine_97286b406018c8659cdb053df840f284))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(56,4-56,16); use=FStar.FunctionalQueue.fst(56,4-56,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_of_seq))
  :named typing_FStar.FunctionalQueue.queue_of_seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,4-28,15); use=FStar.Seq.Base.fsti(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType
      (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)
      (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.seq_to_list))
  :named typing_FStar.Seq.Base.seq_to_list))
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_seq (FStar.FunctionalQueue.queue_of_seq s) == s ==>
;         p pure_result) ==>
;     (forall (b: l: Prims.list a {FStar.List.Tot.Base.length l == FStar.Seq.Base.length s}).
;         FStar.Seq.Base.seq_to_list s == b ==>
;         (forall (pure_result: Prims.unit).
;             FStar.FunctionalQueue.queue_to_list (FStar.FunctionalQueue.queue_of_list b) == b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Base.seq_of_list (FStar.Seq.Base.seq_to_list s) == s ==> p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_seq_queue_bij’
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
      (and (HasType @x0 (Tm_type uu___57)) (HasType @x1 (FStar.Seq.Base.seq uu___57 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(81,3-83,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(80,12-80,48); use=FStar.FunctionalQueue.fst(81,3-83,28)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(80,12-80,48); use=FStar.FunctionalQueue.fst(81,3-83,28)
               (=
                (FStar.FunctionalQueue.queue_to_seq
                 uu___57
                 @x0
                 (FStar.FunctionalQueue.queue_of_seq uu___57 @x0 @x1))
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(81,3-83,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(81,3-83,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(81,3-83,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(81,3-83,28)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(81,3-83,28)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_refine_97286b406018c8659cdb053df840f284 uu___57 @x0 @x1))
             ;; def=FStar.FunctionalQueue.fst(81,8-81,27); use=FStar.FunctionalQueue.fst(81,8-81,27)
             (= (FStar.Seq.Base.seq_to_list uu___57 @x0 @x1) @x3))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(82,8-82,28)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.unit)
                ;; def=FStar.FunctionalQueue.fst(66,12-66,50); use=FStar.FunctionalQueue.fst(82,8-82,28)
                (=
                 (FStar.FunctionalQueue.queue_to_list
                  uu___57
                  @x0
                  (FStar.FunctionalQueue.queue_of_list uu___57 @x0 @x3))
                 @x3))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(83,8-83,26)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.unit)
                   ;; def=FStar.Seq.Properties.fsti(438,12-438,46); use=FStar.FunctionalQueue.fst(83,8-83,26)
                   (=
                    (FStar.Seq.Base.seq_of_list
                     uu___57
                     @x0
                     (FStar.Seq.Base.seq_to_list uu___57 @x0 @x1))
                    @x1))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(83,8-83,26)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(83,8-83,26)
                   (ApplyTT @x2 @x5)))
                 :qid @query.5)))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_seq_queue_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.FunctionalQueue.lemma_seq_queue_bij
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_seq_queue_bij; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.FunctionalQueue.fsti(47,2-47,38); use=FStar.FunctionalQueue.fst(79,4-79,23)
     (=
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
      @x2))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid lemma_FStar.FunctionalQueue.lemma_seq_queue_bij))
  :named lemma_FStar.FunctionalQueue.lemma_seq_queue_bij))
(push) ;; push{1
; universe local constant
(declare-fun uu___56 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.equal (FStar.FunctionalQueue.queue_of_seq (FStar.FunctionalQueue.queue_to_seq
;                   q))
;           q ==>
;         p pure_result) ==>
;     (forall (b: Prims.list a).
;         FStar.FunctionalQueue.queue_to_list q == b ==>
;         (forall (pure_result: Prims.unit).
;             FStar.FunctionalQueue.equal (FStar.FunctionalQueue.queue_of_list (FStar.FunctionalQueue.queue_to_list
;                       q))
;               q ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Base.seq_to_list (FStar.Seq.Base.seq_of_list b) == b ==> p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_queue_seq_bij’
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
      (and (HasType @x0 (Tm_type uu___56)) (HasType @x1 (FStar.FunctionalQueue.queue uu___56 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(87,5-89,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(86,12-86,53); use=FStar.FunctionalQueue.fst(87,5-89,28)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(86,12-86,53); use=FStar.FunctionalQueue.fst(87,5-89,28)
               (Valid
                ;; def=FStar.FunctionalQueue.fst(86,12-86,53); use=FStar.FunctionalQueue.fst(87,5-89,28)
                (FStar.FunctionalQueue.equal
                 uu___56
                 @x0
                 (FStar.FunctionalQueue.queue_of_seq
                  uu___56
                  @x0
                  (FStar.FunctionalQueue.queue_to_seq uu___56 @x0 @x1))
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(87,5-89,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(87,5-89,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(87,5-89,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(87,5-89,28)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(87,5-89,28)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.list uu___56 @x0))
             ;; def=FStar.FunctionalQueue.fst(87,10-87,31); use=FStar.FunctionalQueue.fst(87,10-87,31)
             (= (FStar.FunctionalQueue.queue_to_list uu___56 @x0 @x1) @x3))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(88,8-88,28)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.unit)
                ;; def=FStar.FunctionalQueue.fst(72,12-72,55); use=FStar.FunctionalQueue.fst(88,8-88,28)
                (Valid
                 ;; def=FStar.FunctionalQueue.fst(72,12-72,55); use=FStar.FunctionalQueue.fst(88,8-88,28)
                 (FStar.FunctionalQueue.equal
                  uu___56
                  @x0
                  (FStar.FunctionalQueue.queue_of_list
                   uu___56
                   @x0
                   (FStar.FunctionalQueue.queue_to_list uu___56 @x0 @x1))
                  @x1)))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(89,8-89,26)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.unit)
                   ;; def=FStar.Seq.Properties.fsti(442,12-442,46); use=FStar.FunctionalQueue.fst(89,8-89,26)
                   (=
                    (FStar.Seq.Base.seq_to_list
                     uu___56
                     @x0
                     (FStar.Seq.Base.seq_of_list uu___56 @x0 @x3))
                    @x3))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(89,8-89,26)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(89,8-89,26)
                   (ApplyTT @x2 @x5)))
                 :qid @query.5)))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_queue_seq_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___15 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.FunctionalQueue.queue a)).
;     (forall (x: FStar.FunctionalQueue.queue a). {:pattern Prims.guard_free (k x)} k x) ==>
;     (FStar.Pervasives.Native.fst q == [] ==>
;       FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst ([x], [])) ==>
;       FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd ([x], []))) /\
;     (~(Nil? (FStar.Pervasives.Native.fst q)) ==>
;       (forall (b: Prims.list a).
;           FStar.Pervasives.Native.fst q == b ==>
;           FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst (b,
;                 x :: FStar.Pervasives.Native.snd q)) ==>
;           FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd (b,
;                 x :: FStar.Pervasives.Native.snd q))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let enqueue’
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
       (HasType @x0 (Tm_type uu___15))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FunctionalQueue.queue uu___15 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post uu___15 (FStar.FunctionalQueue.queue uu___15 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.FunctionalQueue.fst(93,6-95,28)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(93,6-95,28)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(93,6-95,28)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(93,6-95,28)
         (and
          (implies
           (and
            ;; def=FStar.FunctionalQueue.fst(93,12-94,10); use=FStar.FunctionalQueue.fst(93,12-94,10)
            (=
             (FStar.Pervasives.Native.fst
              uu___15
              uu___15
              (Prims.list uu___15 @x0)
              (Prims.list uu___15 @x0)
              @x2)
             (Prims.Nil uu___15 @x0))
            ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(94,14-94,17)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.isEmpty
              uu___15
              @x0
              (FStar.Pervasives.Native.fst
               uu___15
               uu___15
               (Prims.list uu___15 @x0)
               (Prims.list uu___15 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___15
                uu___15
                (Prims.list uu___15 @x0)
                (Prims.list uu___15 @x0)
                (Prims.Cons uu___15 @x0 @x1 (Prims.Nil uu___15 @x0))
                (Prims.Nil uu___15 @x0))))))
           ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(94,14-94,17)
           (or
            label_1
            ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(94,14-94,17)
            (BoxBool_proj_0
             (FStar.List.Tot.Base.isEmpty
              uu___15
              @x0
              (FStar.Pervasives.Native.snd
               uu___15
               uu___15
               (Prims.list uu___15 @x0)
               (Prims.list uu___15 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___15
                uu___15
                (Prims.list uu___15 @x0)
                (Prims.list uu___15 @x0)
                (Prims.Cons uu___15 @x0 @x1 (Prims.Nil uu___15 @x0))
                (Prims.Nil uu___15 @x0)))))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(93,6-95,28)
           (not
            ;; def=FStar.FunctionalQueue.fst(93,12-93,17); use=FStar.FunctionalQueue.fst(93,12-93,17)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___15
              @x0
              (FStar.Pervasives.Native.fst
               uu___15
               uu___15
               (Prims.list uu___15 @x0)
               (Prims.list uu___15 @x0)
               @x2))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(93,6-95,28)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Prims.list uu___15 @x0))
               ;; def=FStar.FunctionalQueue.fst(93,12-95,9); use=FStar.FunctionalQueue.fst(93,12-95,9)
               (=
                (FStar.Pervasives.Native.fst
                 uu___15
                 uu___15
                 (Prims.list uu___15 @x0)
                 (Prims.list uu___15 @x0)
                 @x2)
                @x4)
               ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(95,13-95,14)
               (BoxBool_proj_0
                (FStar.List.Tot.Base.isEmpty
                 uu___15
                 @x0
                 (FStar.Pervasives.Native.fst
                  uu___15
                  uu___15
                  (Prims.list uu___15 @x0)
                  (Prims.list uu___15 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___15
                   uu___15
                   (Prims.list uu___15 @x0)
                   (Prims.list uu___15 @x0)
                   @x4
                   (Prims.Cons
                    uu___15
                    @x0
                    @x1
                    (FStar.Pervasives.Native.snd
                     uu___15
                     uu___15
                     (Prims.list uu___15 @x0)
                     (Prims.list uu___15 @x0)
                     @x2)))))))
              ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(95,13-95,14)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(95,13-95,14)
               (BoxBool_proj_0
                (FStar.List.Tot.Base.isEmpty
                 uu___15
                 @x0
                 (FStar.Pervasives.Native.snd
                  uu___15
                  uu___15
                  (Prims.list uu___15 @x0)
                  (Prims.list uu___15 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___15
                   uu___15
                   (Prims.list uu___15 @x0)
                   (Prims.list uu___15 @x0)
                   @x4
                   (Prims.Cons
                    uu___15
                    @x0
                    @x1
                    (FStar.Pervasives.Native.snd
                     uu___15
                     uu___15
                     (Prims.list uu___15 @x0)
                     (Prims.list uu___15 @x0)
                     @x2))))))))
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

; QUERY ID: (FStar.FunctionalQueue.enqueue, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.not_empty (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5542e74c2098708b2a57cce4179a9c2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_ddd44b85040d1947cca83550b7e21966 (Term) Term)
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
; Equation for FStar.FunctionalQueue.not_empty
;;; Fact-ids: Name FStar.FunctionalQueue.not_empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(32,4-32,13); use=FStar.FunctionalQueue.fsti(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.not_empty @u0 @x1 @x2)
     (Prims.l_and
      (Prims.l_not
       (FStar.Seq.Base.equal
        @u0
        @x1
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
        (FStar.Seq.Base.empty @u0 @x1)))
      (Prims.b2t
       (Prims.op_GreaterThan
        (FStar.Seq.Base.length @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
        (BoxInt 0)))))
    :pattern ((FStar.FunctionalQueue.not_empty @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.not_empty))
  :named equation_FStar.FunctionalQueue.not_empty))
; Equation for FStar.Seq.Base.cons
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2) @x3))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.cons))
  :named equation_FStar.Seq.Base.cons))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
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
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_5542e74c2098708b2a57cce4179a9c2e
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; haseq for Tm_refine_ddd44b85040d1947cca83550b7e21966
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0))))
    :qid haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
  :named haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
; Lemma: FStar.FunctionalQueue.lemma_queue_seq_bij
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_queue_seq_bij; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     ;; def=FStar.FunctionalQueue.fsti(51,2-51,43); use=FStar.FunctionalQueue.fst(85,4-85,23)
     (Valid
      ;; def=FStar.FunctionalQueue.fsti(51,2-51,43); use=FStar.FunctionalQueue.fst(85,4-85,23)
      (FStar.FunctionalQueue.equal
       @u0
       @x1
       (FStar.FunctionalQueue.queue_of_seq @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
       @x2)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid lemma_FStar.FunctionalQueue.lemma_queue_seq_bij))
  :named lemma_FStar.FunctionalQueue.lemma_queue_seq_bij))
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
; Lemma: FStar.Seq.Base.lemma_seq_to_list_cons
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_to_list_cons; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(88,11-88,55); use=FStar.Seq.Base.fsti(88,11-88,55)
     (=
      (FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
      (Prims.Cons @u0 @x1 @x2 (FStar.Seq.Base.seq_to_list @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_seq_to_list_cons))
  :named lemma_FStar.Seq.Base.lemma_seq_to_list_cons))
; Lemma: FStar.Seq.Properties.cons_head_tail
;;; Fact-ids: Name FStar.Seq.Properties.cons_head_tail; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(527,11-527,40); use=FStar.Seq.Properties.fsti(527,11-527,40)
     (=
      @x2
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.cons_head_tail))
  :named lemma_FStar.Seq.Properties.cons_head_tail))
; Lemma: FStar.Seq.Properties.cons_index_slice
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x3)))
     ;; def=FStar.Seq.Properties.fsti(599,11-599,58); use=FStar.Seq.Properties.fsti(599,11-599,58)
     (=
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4)))
    :qid lemma_FStar.Seq.Properties.cons_index_slice))
  :named lemma_FStar.Seq.Properties.cons_index_slice))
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(595,11-595,16); use=FStar.Seq.Properties.fsti(595,11-595,16)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(595,20-595,33); use=FStar.Seq.Properties.fsti(595,20-595,33)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(596,9-596,17); use=FStar.Seq.Properties.fsti(596,9-596,17)
      (= @x1 (Prims.op_Addition @x2 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2)))
    :qid refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.not_empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(32,4-32,13); use=FStar.FunctionalQueue.fsti(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.not_empty @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FunctionalQueue.not_empty @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.not_empty))
  :named typing_FStar.FunctionalQueue.not_empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.cons @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.cons))
  :named typing_FStar.Seq.Base.cons))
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
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___24 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7064271eb7f3fc9b65cf14c682686963 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(97,22-97,46); use=FStar.FunctionalQueue.fst(97,22-97,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(97,22-97,46); use=FStar.FunctionalQueue.fst(97,22-97,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.FunctionalQueue.queue @u2 @x3))
      ;; def=FStar.FunctionalQueue.fst(97,33-97,44); use=FStar.FunctionalQueue.fst(97,33-97,44)
      (Valid
       ;; def=FStar.FunctionalQueue.fst(97,33-97,44); use=FStar.FunctionalQueue.fst(97,33-97,44)
       (FStar.FunctionalQueue.not_empty @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
; haseq for Tm_refine_7064271eb7f3fc9b65cf14c682686963
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(97,22-97,46); use=FStar.FunctionalQueue.fst(97,22-97,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.FunctionalQueue.queue @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1))))
    :qid haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (match FStar.FunctionalQueue.queue_to_list q with
;       | [] ->
;         FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q))
;           seq![]
;       | hd :: tl ->
;         FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q) ==
;         FStar.Seq.Base.cons hd (FStar.Seq.Base.seq_of_list tl) /\
;         FStar.Seq.Properties.head (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q
;               )) ==
;         hd /\
;         FStar.Seq.Properties.tail (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q
;               )) ==
;         FStar.Seq.Base.seq_of_list tl) ==>
;     (forall (b: Prims.list a).
;         FStar.Pervasives.Native.fst q == b ==>
;         (~(Cons? b) ==> Prims.l_False) /\
;         (forall (b: a) (b: Prims.list a).
;             b == b :: b ==>
;             (forall (k: Prims.pure_post (a & FStar.FunctionalQueue.queue a)).
;                 (forall (x: a & FStar.FunctionalQueue.queue a). {:pattern Prims.guard_free (k x)}
;                     k x) ==>
;                 (b == [] ==>
;                   FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst (FStar.List.Tot.Base.rev (
;                             FStar.Pervasives.Native.snd q),
;                         [])) ==>
;                   FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd (FStar.List.Tot.Base.rev (
;                             FStar.Pervasives.Native.snd q),
;                         []))) /\
;                 (~(Nil? b) ==>
;                   (forall (b: Prims.list a).
;                       b == b ==>
;                       FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.fst (b,
;                             FStar.Pervasives.Native.snd q)) ==>
;                       FStar.List.Tot.Base.isEmpty (FStar.Pervasives.Native.snd (b,
;                             FStar.Pervasives.Native.snd q)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let dequeue’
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
       (HasType @x0 (Tm_type uu___24))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___24 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(99,6-99,33)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          (let ((@lb3 (FStar.FunctionalQueue.queue_to_list uu___24 @x0 @x1)))
           (ite
            (is-Prims.Nil @lb3)
            ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(99,6-99,33)
            (Valid
             ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(99,6-99,33)
             (FStar.Seq.Base.equal
              uu___24
              @x0
              (FStar.Seq.Base.seq_of_list
               uu___24
               @x0
               (FStar.FunctionalQueue.queue_to_list uu___24 @x0 @x1))
              (FStar.Seq.Base.empty uu___24 @x0)))
            (ite
             (is-Prims.Cons @lb3)
             ;; def=FStar.Seq.Properties.fsti(433,31-434,57); use=FStar.FunctionalQueue.fst(99,6-99,33)
             (and
              ;; def=FStar.Seq.Properties.fsti(433,31-433,60); use=FStar.FunctionalQueue.fst(99,6-99,33)
              (=
               (FStar.Seq.Base.seq_of_list
                uu___24
                @x0
                (FStar.FunctionalQueue.queue_to_list uu___24 @x0 @x1))
               (FStar.Seq.Base.cons
                uu___24
                @x0
                (Prims.Cons_@hd @lb3)
                (FStar.Seq.Base.seq_of_list uu___24 @x0 (Prims.Cons_@tl @lb3))))
              ;; def=FStar.Seq.Properties.fsti(434,15-434,27); use=FStar.FunctionalQueue.fst(99,6-99,33)
              (=
               (FStar.Seq.Properties.head
                uu___24
                @x0
                (FStar.Seq.Base.seq_of_list
                 uu___24
                 @x0
                 (FStar.FunctionalQueue.queue_to_list uu___24 @x0 @x1)))
               (Prims.Cons_@hd @lb3))
              ;; def=FStar.Seq.Properties.fsti(434,31-434,57); use=FStar.FunctionalQueue.fst(99,6-99,33)
              (=
               (FStar.Seq.Properties.tail
                uu___24
                @x0
                (FStar.Seq.Base.seq_of_list
                 uu___24
                 @x0
                 (FStar.FunctionalQueue.queue_to_list uu___24 @x0 @x1)))
               (FStar.Seq.Base.seq_of_list uu___24 @x0 (Prims.Cons_@tl @lb3))))
             Unreachable))))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(99,6-103,30)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.list uu___24 @x0))
             ;; def=FStar.FunctionalQueue.fst(100,10-100,26); use=FStar.FunctionalQueue.fst(100,10-100,26)
             (=
              (FStar.Pervasives.Native.fst
               uu___24
               uu___24
               (Prims.list uu___24 @x0)
               (Prims.list uu___24 @x0)
               @x1)
              @x3))
            ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(99,6-103,30)
            (and
             (implies
              ;; def=FStar.FunctionalQueue.fst(100,10-100,18); use=FStar.FunctionalQueue.fst(100,10-100,18)
              (not
               ;; def=FStar.FunctionalQueue.fst(100,10-100,18); use=FStar.FunctionalQueue.fst(100,10-100,18)
               (BoxBool_proj_0 (Prims.uu___is_Cons uu___24 @x0 @x3)))
              label_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(99,6-103,30)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 @x0)
                ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(99,6-103,30)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (Prims.list uu___24 @x0))
                    ;; def=FStar.FunctionalQueue.fst(100,10-100,18); use=FStar.FunctionalQueue.fst(100,10-100,18)
                    (= @x3 (Prims.Cons uu___24 @x0 @x4 @x5)))
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType
                        @x6
                        (Prims.pure_post
                         uu___24
                         (FStar.Pervasives.Native.tuple2
                          uu___24
                          uu___24
                          @x0
                          (FStar.FunctionalQueue.queue uu___24 @x0))))
                       ;; def=Prims.fst(368,29-368,90); use=FStar.FunctionalQueue.fst(99,6-103,30)
                       (forall ((@x7 Term))
                        (! ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(99,6-103,30)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(99,6-103,30)
                          (ApplyTT @x6 @x7))
                         :pattern ((ApplyTT @x6 @x7))
                         :qid @query.6)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(99,6-103,30)
                      (and
                       (implies
                        (and
                         ;; def=FStar.FunctionalQueue.fst(100,16-102,10); use=FStar.FunctionalQueue.fst(101,12-102,10)
                         (= @x5 (Prims.Nil uu___24 @x0))
                         ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(102,18-102,37)
                         (BoxBool_proj_0
                          (FStar.List.Tot.Base.isEmpty
                           uu___24
                           @x0
                           (FStar.Pervasives.Native.fst
                            uu___24
                            uu___24
                            (Prims.list uu___24 @x0)
                            (Prims.list uu___24 @x0)
                            (FStar.Pervasives.Native.Mktuple2
                             uu___24
                             uu___24
                             (Prims.list uu___24 @x0)
                             (Prims.list uu___24 @x0)
                             (FStar.List.Tot.Base.rev
                              uu___24
                              @x0
                              (FStar.Pervasives.Native.snd
                               uu___24
                               uu___24
                               (Prims.list uu___24 @x0)
                               (Prims.list uu___24 @x0)
                               @x1))
                             (Prims.Nil uu___24 @x0))))))
                        ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(102,18-102,37)
                        (or
                         label_2
                         ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(102,18-102,37)
                         (BoxBool_proj_0
                          (FStar.List.Tot.Base.isEmpty
                           uu___24
                           @x0
                           (FStar.Pervasives.Native.snd
                            uu___24
                            uu___24
                            (Prims.list uu___24 @x0)
                            (Prims.list uu___24 @x0)
                            (FStar.Pervasives.Native.Mktuple2
                             uu___24
                             uu___24
                             (Prims.list uu___24 @x0)
                             (Prims.list uu___24 @x0)
                             (FStar.List.Tot.Base.rev
                              uu___24
                              @x0
                              (FStar.Pervasives.Native.snd
                               uu___24
                               uu___24
                               (Prims.list uu___24 @x0)
                               (Prims.list uu___24 @x0)
                               @x1))
                             (Prims.Nil uu___24 @x0)))))))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(99,6-103,30)
                        (not
                         ;; def=FStar.FunctionalQueue.fst(100,16-100,18); use=FStar.FunctionalQueue.fst(101,12-101,14)
                         (BoxBool_proj_0 (Prims.uu___is_Nil uu___24 @x0 @x5)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(99,6-103,30)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 (Prims.list uu___24 @x0))
                            ;; def=FStar.FunctionalQueue.fst(100,16-103,9); use=FStar.FunctionalQueue.fst(101,12-103,9)
                            (= @x5 @x7)
                            ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(103,17-103,30)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.isEmpty
                              uu___24
                              @x0
                              (FStar.Pervasives.Native.fst
                               uu___24
                               uu___24
                               (Prims.list uu___24 @x0)
                               (Prims.list uu___24 @x0)
                               (FStar.Pervasives.Native.Mktuple2
                                uu___24
                                uu___24
                                (Prims.list uu___24 @x0)
                                (Prims.list uu___24 @x0)
                                @x5
                                (FStar.Pervasives.Native.snd
                                 uu___24
                                 uu___24
                                 (Prims.list uu___24 @x0)
                                 (Prims.list uu___24 @x0)
                                 @x1))))))
                           ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(103,17-103,30)
                           (or
                            label_3
                            ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(103,17-103,30)
                            (BoxBool_proj_0
                             (FStar.List.Tot.Base.isEmpty
                              uu___24
                              @x0
                              (FStar.Pervasives.Native.snd
                               uu___24
                               uu___24
                               (Prims.list uu___24 @x0)
                               (Prims.list uu___24 @x0)
                               (FStar.Pervasives.Native.Mktuple2
                                uu___24
                                uu___24
                                (Prims.list uu___24 @x0)
                                (Prims.list uu___24 @x0)
                                @x5
                                (FStar.Pervasives.Native.snd
                                 uu___24
                                 uu___24
                                 (Prims.list uu___24 @x0)
                                 (Prims.list uu___24 @x0)
                                 @x1)))))))
                          :qid @query.7)))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.dequeue, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_7064271eb7f3fc9b65cf14c682686963 (Universe Term) Term)
; haseq for Tm_refine_7064271eb7f3fc9b65cf14c682686963
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.FunctionalQueue.queue @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1))))
    :qid haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
; refinement_interpretation
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.FunctionalQueue.queue @u2 @x3))
      ;; def=FStar.FunctionalQueue.fsti(56,33-56,44); use=FStar.FunctionalQueue.fst(97,4-97,11)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(56,33-56,44); use=FStar.FunctionalQueue.fst(97,4-97,11)
       (FStar.FunctionalQueue.not_empty @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
(push) ;; push{1
; universe local constant
(declare-fun uu___18 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (match FStar.FunctionalQueue.queue_to_list q with
;       | [] ->
;         FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q))
;           seq![]
;       | hd :: tl ->
;         FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q) ==
;         FStar.Seq.Base.cons hd (FStar.Seq.Base.seq_of_list tl) /\
;         FStar.Seq.Properties.head (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q
;               )) ==
;         hd /\
;         FStar.Seq.Properties.tail (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q
;               )) ==
;         FStar.Seq.Base.seq_of_list tl) ==>
;     Cons? (FStar.Pervasives.Native.fst q)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let peek’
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
       (HasType @x0 (Tm_type uu___18))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___18 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(107,6-107,33)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          (let ((@lb3 (FStar.FunctionalQueue.queue_to_list uu___18 @x0 @x1)))
           (ite
            (is-Prims.Nil @lb3)
            ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(107,6-107,33)
            (Valid
             ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(107,6-107,33)
             (FStar.Seq.Base.equal
              uu___18
              @x0
              (FStar.Seq.Base.seq_of_list
               uu___18
               @x0
               (FStar.FunctionalQueue.queue_to_list uu___18 @x0 @x1))
              (FStar.Seq.Base.empty uu___18 @x0)))
            (ite
             (is-Prims.Cons @lb3)
             ;; def=FStar.Seq.Properties.fsti(433,31-434,57); use=FStar.FunctionalQueue.fst(107,6-107,33)
             (and
              ;; def=FStar.Seq.Properties.fsti(433,31-433,60); use=FStar.FunctionalQueue.fst(107,6-107,33)
              (=
               (FStar.Seq.Base.seq_of_list
                uu___18
                @x0
                (FStar.FunctionalQueue.queue_to_list uu___18 @x0 @x1))
               (FStar.Seq.Base.cons
                uu___18
                @x0
                (Prims.Cons_@hd @lb3)
                (FStar.Seq.Base.seq_of_list uu___18 @x0 (Prims.Cons_@tl @lb3))))
              ;; def=FStar.Seq.Properties.fsti(434,15-434,27); use=FStar.FunctionalQueue.fst(107,6-107,33)
              (=
               (FStar.Seq.Properties.head
                uu___18
                @x0
                (FStar.Seq.Base.seq_of_list
                 uu___18
                 @x0
                 (FStar.FunctionalQueue.queue_to_list uu___18 @x0 @x1)))
               (Prims.Cons_@hd @lb3))
              ;; def=FStar.Seq.Properties.fsti(434,31-434,57); use=FStar.FunctionalQueue.fst(107,6-107,33)
              (=
               (FStar.Seq.Properties.tail
                uu___18
                @x0
                (FStar.Seq.Base.seq_of_list
                 uu___18
                 @x0
                 (FStar.FunctionalQueue.queue_to_list uu___18 @x0 @x1)))
               (FStar.Seq.Base.seq_of_list uu___18 @x0 (Prims.Cons_@tl @lb3))))
             Unreachable))))
         ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.FunctionalQueue.fst(108,13-108,20)
         (or
          label_1
          ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=FStar.FunctionalQueue.fst(108,13-108,20)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___18
            @x0
            (FStar.Pervasives.Native.fst
             uu___18
             uu___18
             (Prims.list uu___18 @x0)
             (Prims.list uu___18 @x0)
             @x1)))))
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

; QUERY ID: (FStar.FunctionalQueue.peek, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_seq FStar.FunctionalQueue.empty == seq![] ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.seq_of_list (FStar.Seq.Base.seq_to_list seq![]) == seq![] ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_empty_ok’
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
      (HasType @x0 (Tm_type uu___53))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(112,4-112,35)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(111,12-111,48); use=FStar.FunctionalQueue.fst(112,4-112,35)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(111,12-111,48); use=FStar.FunctionalQueue.fst(112,4-112,35)
               (=
                (FStar.FunctionalQueue.queue_to_seq
                 uu___53
                 @x0
                 (FStar.FunctionalQueue.empty uu___53 @x0))
                (FStar.Seq.Base.empty uu___53 @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(112,4-112,35)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.Seq.Properties.fsti(438,12-438,46); use=FStar.FunctionalQueue.fst(112,4-112,22)
             (=
              (FStar.Seq.Base.seq_of_list
               uu___53
               @x0
               (FStar.Seq.Base.seq_to_list uu___53 @x0 (FStar.Seq.Base.empty uu___53 @x0)))
              (FStar.Seq.Base.empty uu___53 @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(112,4-112,35)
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

; QUERY ID: (FStar.FunctionalQueue.lemma_empty_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.enqueue (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.snoc (Universe Term Term) Term)
; Equation for FStar.FunctionalQueue.enqueue
;;; Fact-ids: Name FStar.FunctionalQueue.enqueue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(91,4-91,11); use=FStar.FunctionalQueue.fst(91,4-91,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3)
     (let
       ((@lb4 (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x3)))
      (ite
       (is-Prims.Nil @lb4)
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        (Prims.Cons @u0 @x1 @x2 (Prims.Nil @u0 @x1))
        (Prims.Nil @u0 @x1))
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        @lb4
        (Prims.Cons
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x3))))))
    :pattern ((FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3))
    :qid equation_FStar.FunctionalQueue.enqueue))
  :named equation_FStar.FunctionalQueue.enqueue))
; Equation for FStar.List.Tot.Base.snoc
;;; Fact-ids: Name FStar.List.Tot.Base.snoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(137,4-137,8); use=FStar.List.Tot.Base.fst(137,4-137,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.snoc @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (FStar.List.Tot.Base.append
       @u0
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (Prims.Cons @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (Prims.Nil @u0 @x1)))))
    :pattern ((FStar.List.Tot.Base.snoc @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.snoc))
  :named equation_FStar.List.Tot.Base.snoc))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.enqueue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(91,4-91,11); use=FStar.FunctionalQueue.fst(91,4-91,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3))
    :qid typing_FStar.FunctionalQueue.enqueue))
  :named typing_FStar.FunctionalQueue.enqueue))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.snoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(137,4-137,8); use=FStar.List.Tot.Base.fst(137,4-137,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) @x1)))
     (HasType (FStar.List.Tot.Base.snoc @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.snoc @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.snoc))
  :named typing_FStar.List.Tot.Base.snoc))
(push) ;; push{1
; universe local constant
(declare-fun uu___194 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_list (FStar.FunctionalQueue.enqueue x q) ==
;         FStar.List.Tot.Base.snoc (FStar.FunctionalQueue.queue_to_list q, x) ==>
;         p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (FStar.Pervasives.Native.fst q == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? (FStar.Pervasives.Native.fst q)) ==>
;           (forall (b: Prims.list a).
;               FStar.Pervasives.Native.fst q == b ==>
;               (forall (pure_result: Prims.unit).
;                   b @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) @ [x] ==
;                   (b @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q)) @ [x] ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.List.Tot.Base.rev ([x] @ FStar.Pervasives.Native.snd q) ==
;                       FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) @
;                       FStar.List.Tot.Base.rev [x] ==>
;                       k pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_enqueue_ok_list’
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
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FunctionalQueue.queue uu___194 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(116,6-121,7)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(115,12-115,73); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(115,12-115,73); use=FStar.FunctionalQueue.fst(116,6-121,7)
               (=
                (FStar.FunctionalQueue.queue_to_list
                 uu___194
                 @x0
                 (FStar.FunctionalQueue.enqueue uu___194 @x0 @x1 @x2))
                (FStar.List.Tot.Base.snoc
                 uu___194
                 @x0
                 (FStar.Pervasives.Native.Mktuple2
                  uu___194
                  uu___194
                  (Prims.list uu___194 @x0)
                  @x0
                  (FStar.FunctionalQueue.queue_to_list uu___194 @x0 @x2)
                  @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(116,6-121,7)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(116,6-121,7)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(116,6-121,7)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(116,6-121,7)
             (forall ((@x5 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(116,6-121,7)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(116,6-121,7)
                 (ApplyTT @x3 @x5))
                ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(116,6-121,7)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(116,6-121,7)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(116,6-121,7)
            (and
             (implies
              ;; def=FStar.FunctionalQueue.fst(116,12-117,10); use=FStar.FunctionalQueue.fst(116,12-117,10)
              (=
               (FStar.Pervasives.Native.fst
                uu___194
                uu___194
                (Prims.list uu___194 @x0)
                (Prims.list uu___194 @x0)
                @x2)
               (Prims.Nil uu___194 @x0))
              ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(116,6-121,7)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.FunctionalQueue.fst(116,6-121,7)
                  (ApplyTT @x4 @x5)))
                :qid @query.5)))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (not
               ;; def=FStar.FunctionalQueue.fst(116,12-116,17); use=FStar.FunctionalQueue.fst(116,12-116,17)
               (BoxBool_proj_0
                (Prims.uu___is_Nil
                 uu___194
                 @x0
                 (FStar.Pervasives.Native.fst
                  uu___194
                  uu___194
                  (Prims.list uu___194 @x0)
                  (Prims.list uu___194 @x0)
                  @x2))))
              ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(116,6-121,7)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Prims.list uu___194 @x0))
                  ;; def=FStar.FunctionalQueue.fst(116,12-118,9); use=FStar.FunctionalQueue.fst(116,12-118,9)
                  (=
                   (FStar.Pervasives.Native.fst
                    uu___194
                    uu___194
                    (Prims.list uu___194 @x0)
                    (Prims.list uu___194 @x0)
                    @x2)
                   @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(119,10-119,22)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=FStar.FunctionalQueue.fst(119,10-119,22)
                     (=
                      (FStar.List.Tot.Base.op_At
                       uu___194
                       @x0
                       @x5
                       (FStar.List.Tot.Base.op_At
                        uu___194
                        @x0
                        (FStar.List.Tot.Base.rev
                         uu___194
                         @x0
                         (FStar.Pervasives.Native.snd
                          uu___194
                          uu___194
                          (Prims.list uu___194 @x0)
                          (Prims.list uu___194 @x0)
                          @x2))
                        (Prims.Cons uu___194 @x0 @x1 (Prims.Nil uu___194 @x0))))
                      (FStar.List.Tot.Base.op_At
                       uu___194
                       @x0
                       (FStar.List.Tot.Base.op_At
                        uu___194
                        @x0
                        @x5
                        (FStar.List.Tot.Base.rev
                         uu___194
                         @x0
                         (FStar.Pervasives.Native.snd
                          uu___194
                          uu___194
                          (Prims.list uu___194 @x0)
                          (Prims.list uu___194 @x0)
                          @x2)))
                       (Prims.Cons uu___194 @x0 @x1 (Prims.Nil uu___194 @x0)))))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(120,10-120,20)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.List.Tot.Properties.fsti(245,17-245,55); use=FStar.FunctionalQueue.fst(120,10-120,20)
                        (=
                         (FStar.List.Tot.Base.rev
                          uu___194
                          @x0
                          (FStar.List.Tot.Base.op_At
                           uu___194
                           @x0
                           (Prims.Cons uu___194 @x0 @x1 (Prims.Nil uu___194 @x0))
                           (FStar.Pervasives.Native.snd
                            uu___194
                            uu___194
                            (Prims.list uu___194 @x0)
                            (Prims.list uu___194 @x0)
                            @x2)))
                         (FStar.List.Tot.Base.op_At
                          uu___194
                          @x0
                          (FStar.List.Tot.Base.rev
                           uu___194
                           @x0
                           (FStar.Pervasives.Native.snd
                            uu___194
                            uu___194
                            (Prims.list uu___194 @x0)
                            (Prims.list uu___194 @x0)
                            @x2))
                          (FStar.List.Tot.Base.rev
                           uu___194
                           @x0
                           (Prims.Cons uu___194 @x0 @x1 (Prims.Nil uu___194 @x0))))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(120,10-120,20)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(120,10-120,20)
                        (ApplyTT @x4 @x7)))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_enqueue_ok_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; universe local constant
(declare-fun uu___519 () Universe)
; a : Type (Type)
(declare-fun x_b53501b5e89bb43619017efdda24645c_1 () Term)
; binder_x_b53501b5e89bb43619017efdda24645c_1
;;; Fact-ids: 
(assert
 (! (HasType x_b53501b5e89bb43619017efdda24645c_1 (Tm_type uu___519))
  :named binder_x_b53501b5e89bb43619017efdda24645c_1))
; l1 : Prims.list a (Prims.list a)
(declare-fun x_77ed06f73f2f6eb8626365b1ac69b9c0_2 () Term)
; binder_x_77ed06f73f2f6eb8626365b1ac69b9c0_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_77ed06f73f2f6eb8626365b1ac69b9c0_2
   (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1))
  :named binder_x_77ed06f73f2f6eb8626365b1ac69b9c0_2))
; l2 : Prims.list a (Prims.list a)
(declare-fun x_77ed06f73f2f6eb8626365b1ac69b9c0_3 () Term)
; binder_x_77ed06f73f2f6eb8626365b1ac69b9c0_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_77ed06f73f2f6eb8626365b1ac69b9c0_3
   (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1))
  :named binder_x_77ed06f73f2f6eb8626365b1ac69b9c0_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.FunctionalQueue.lemma_append_seq_of_list_dist (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.FunctionalQueue.lemma_append_seq_of_list_dist@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (l1 @ l2))
;         (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list l1) (FStar.Seq.Base.seq_of_list l2)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l1) /\ ~(Cons? l1) ==> Prims.l_False) /\
;       (l1 == [] ==> (forall (pure_result: Prims.unit). [] @ l2 == l2 ==> k pure_result)) /\
;       (~(Nil? l1) ==>
;         (forall (b: a) (b: Prims.list a).
;             l1 == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Base.seq_of_list (b :: (b @ l2)) ==
;                 FStar.Seq.Base.cons b (FStar.Seq.Base.seq_of_list (b @ l2)) /\
;                 FStar.Seq.Properties.head (FStar.Seq.Base.seq_of_list (b :: (b @ l2))) == b /\
;                 FStar.Seq.Properties.tail (FStar.Seq.Base.seq_of_list (b :: (b @ l2))) ==
;                 FStar.Seq.Base.seq_of_list (b @ l2) ==>
;                 (b << l1 \/ b === l1 /\ l2 << l2) /\
;                 (forall (any_result: Prims.list a).
;                     l2 == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (b @ l2))
;                           (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                               (FStar.Seq.Base.seq_of_list l2)) ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.Seq.Base.append (FStar.Seq.Base.cons b
;                                   (FStar.Seq.Base.seq_of_list b))
;                               (FStar.Seq.Base.seq_of_list l2) ==
;                             FStar.Seq.Base.cons b
;                               (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                                   (FStar.Seq.Base.seq_of_list l2)) ==>
;                             (forall (pure_result: Prims.unit).
;                                 FStar.Seq.Base.seq_of_list (b :: b) ==
;                                 FStar.Seq.Base.cons b (FStar.Seq.Base.seq_of_list b) /\
;                                 FStar.Seq.Properties.head (FStar.Seq.Base.seq_of_list (b :: b)) == b /\
;                                 FStar.Seq.Properties.tail (FStar.Seq.Base.seq_of_list (b :: b)) ==
;                                 FStar.Seq.Base.seq_of_list b ==>
;                                 k pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_append_seq_of_list_dist’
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
   ;; def=FStar.FunctionalQueue.fst(125,6-133,9); use=FStar.FunctionalQueue.fst(125,6-133,9)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(125,6-133,9)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(125,6-133,9)
           (or
            label_2
            ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(125,6-133,9)
            (Valid
             ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(125,6-133,9)
             (FStar.Seq.Base.equal
              uu___519
              x_b53501b5e89bb43619017efdda24645c_1
              (FStar.Seq.Base.seq_of_list
               uu___519
               x_b53501b5e89bb43619017efdda24645c_1
               (FStar.List.Tot.Base.append
                uu___519
                x_b53501b5e89bb43619017efdda24645c_1
                x_77ed06f73f2f6eb8626365b1ac69b9c0_2
                x_77ed06f73f2f6eb8626365b1ac69b9c0_3))
              (FStar.Seq.Base.append
               uu___519
               x_b53501b5e89bb43619017efdda24645c_1
               (FStar.Seq.Base.seq_of_list
                uu___519
                x_b53501b5e89bb43619017efdda24645c_1
                x_77ed06f73f2f6eb8626365b1ac69b9c0_2)
               (FStar.Seq.Base.seq_of_list
                uu___519
                x_b53501b5e89bb43619017efdda24645c_1
                x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(125,6-133,9)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(125,6-133,9)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(125,6-133,9)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(125,6-133,9)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(125,6-133,9)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(125,6-133,9)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(125,6-133,9)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(125,6-133,9)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(125,6-133,9)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(125,6-133,9)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(125,6-133,9)
         (and
          (implies
           ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
           (and
            ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
            (not
             ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___519
               x_b53501b5e89bb43619017efdda24645c_1
               x_77ed06f73f2f6eb8626365b1ac69b9c0_2)))
            ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
            (not
             ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___519
               x_b53501b5e89bb43619017efdda24645c_1
               x_77ed06f73f2f6eb8626365b1ac69b9c0_2))))
           label_3)
          (implies
           ;; def=FStar.FunctionalQueue.fst(123,49-126,12); use=FStar.FunctionalQueue.fst(125,12-126,12)
           (=
            x_77ed06f73f2f6eb8626365b1ac69b9c0_2
            (Prims.Nil uu___519 x_b53501b5e89bb43619017efdda24645c_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(126,18-126,30)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.List.Tot.Properties.fsti(119,17-119,28); use=FStar.FunctionalQueue.fst(126,18-126,30)
               (=
                (FStar.List.Tot.Base.op_At
                 uu___519
                 x_b53501b5e89bb43619017efdda24645c_1
                 (Prims.Nil uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                 x_77ed06f73f2f6eb8626365b1ac69b9c0_3)
                x_77ed06f73f2f6eb8626365b1ac69b9c0_3))
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(126,18-126,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(126,18-126,30)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(125,6-133,9)
           (not
            ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(125,12-125,14)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___519
              x_b53501b5e89bb43619017efdda24645c_1
              x_77ed06f73f2f6eb8626365b1ac69b9c0_2)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(125,6-133,9)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_b53501b5e89bb43619017efdda24645c_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(125,6-133,9)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1))
                  ;; def=FStar.FunctionalQueue.fst(123,49-127,18); use=FStar.FunctionalQueue.fst(125,12-127,18)
                  (=
                   x_77ed06f73f2f6eb8626365b1ac69b9c0_2
                   (Prims.Cons uu___519 x_b53501b5e89bb43619017efdda24645c_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(129,12-129,39)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.Seq.Properties.fsti(433,31-433,60); use=FStar.FunctionalQueue.fst(129,12-129,39)
                     (=
                      (FStar.Seq.Base.seq_of_list
                       uu___519
                       x_b53501b5e89bb43619017efdda24645c_1
                       (Prims.Cons
                        uu___519
                        x_b53501b5e89bb43619017efdda24645c_1
                        @x2
                        (FStar.List.Tot.Base.append
                         uu___519
                         x_b53501b5e89bb43619017efdda24645c_1
                         @x3
                         x_77ed06f73f2f6eb8626365b1ac69b9c0_3)))
                      (FStar.Seq.Base.cons
                       uu___519
                       x_b53501b5e89bb43619017efdda24645c_1
                       @x2
                       (FStar.Seq.Base.seq_of_list
                        uu___519
                        x_b53501b5e89bb43619017efdda24645c_1
                        (FStar.List.Tot.Base.append
                         uu___519
                         x_b53501b5e89bb43619017efdda24645c_1
                         @x3
                         x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))
                     ;; def=FStar.Seq.Properties.fsti(434,15-434,27); use=FStar.FunctionalQueue.fst(129,12-129,39)
                     (=
                      (FStar.Seq.Properties.head
                       uu___519
                       x_b53501b5e89bb43619017efdda24645c_1
                       (FStar.Seq.Base.seq_of_list
                        uu___519
                        x_b53501b5e89bb43619017efdda24645c_1
                        (Prims.Cons
                         uu___519
                         x_b53501b5e89bb43619017efdda24645c_1
                         @x2
                         (FStar.List.Tot.Base.append
                          uu___519
                          x_b53501b5e89bb43619017efdda24645c_1
                          @x3
                          x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))
                      @x2)
                     ;; def=FStar.Seq.Properties.fsti(434,31-434,57); use=FStar.FunctionalQueue.fst(129,12-129,39)
                     (=
                      (FStar.Seq.Properties.tail
                       uu___519
                       x_b53501b5e89bb43619017efdda24645c_1
                       (FStar.Seq.Base.seq_of_list
                        uu___519
                        x_b53501b5e89bb43619017efdda24645c_1
                        (Prims.Cons
                         uu___519
                         x_b53501b5e89bb43619017efdda24645c_1
                         @x2
                         (FStar.List.Tot.Base.append
                          uu___519
                          x_b53501b5e89bb43619017efdda24645c_1
                          @x3
                          x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))
                      (FStar.Seq.Base.seq_of_list
                       uu___519
                       x_b53501b5e89bb43619017efdda24645c_1
                       (FStar.List.Tot.Base.append
                        uu___519
                        x_b53501b5e89bb43619017efdda24645c_1
                        @x3
                        x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(125,6-133,9)
                    (and
                     ;; def=FStar.FunctionalQueue.fst(123,49-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                     (or
                      label_4
                      ;; def=FStar.FunctionalQueue.fst(125,6-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                      (Valid
                       ;; def=FStar.FunctionalQueue.fst(125,6-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                       (Prims.precedes
                        uu___519
                        uu___519
                        (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                        (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                        @x3
                        x_77ed06f73f2f6eb8626365b1ac69b9c0_2))
                      ;; def=FStar.FunctionalQueue.fst(123,49-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                      (and
                       ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(130,45-130,47)
                       (Valid
                        ;; def=FStar.FunctionalQueue.fst(123,49-123,51); use=FStar.FunctionalQueue.fst(130,45-130,47)
                        (Prims.op_Equals_Equals_Equals
                         uu___519
                         (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                         (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                         @x3
                         x_77ed06f73f2f6eb8626365b1ac69b9c0_2))
                       ;; def=FStar.FunctionalQueue.fst(125,6-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                       (Valid
                        ;; def=FStar.FunctionalQueue.fst(125,6-133,9); use=FStar.FunctionalQueue.fst(130,45-130,47)
                        (Prims.precedes
                         uu___519
                         uu___519
                         (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                         (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1)
                         x_77ed06f73f2f6eb8626365b1ac69b9c0_3
                         x_77ed06f73f2f6eb8626365b1ac69b9c0_3))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(125,6-133,9)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___519 x_b53501b5e89bb43619017efdda24645c_1))
                         ;; def=FStar.FunctionalQueue.fst(123,52-123,54); use=FStar.FunctionalQueue.fst(125,6-133,9)
                         (= x_77ed06f73f2f6eb8626365b1ac69b9c0_3 @x5))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(130,12-130,41)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(130,12-130,41)
                            (Valid
                             ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(130,12-130,41)
                             (FStar.Seq.Base.equal
                              uu___519
                              x_b53501b5e89bb43619017efdda24645c_1
                              (FStar.Seq.Base.seq_of_list
                               uu___519
                               x_b53501b5e89bb43619017efdda24645c_1
                               (FStar.List.Tot.Base.append
                                uu___519
                                x_b53501b5e89bb43619017efdda24645c_1
                                @x3
                                x_77ed06f73f2f6eb8626365b1ac69b9c0_3))
                              (FStar.Seq.Base.append
                               uu___519
                               x_b53501b5e89bb43619017efdda24645c_1
                               (FStar.Seq.Base.seq_of_list
                                uu___519
                                x_b53501b5e89bb43619017efdda24645c_1
                                @x3)
                               (FStar.Seq.Base.seq_of_list
                                uu___519
                                x_b53501b5e89bb43619017efdda24645c_1
                                x_77ed06f73f2f6eb8626365b1ac69b9c0_3)))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(131,16-131,27)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 Prims.unit)
                               ;; def=FStar.Seq.Properties.fsti(565,11-565,59); use=FStar.FunctionalQueue.fst(131,16-131,27)
                               (=
                                (FStar.Seq.Base.append
                                 uu___519
                                 x_b53501b5e89bb43619017efdda24645c_1
                                 (FStar.Seq.Base.cons
                                  uu___519
                                  x_b53501b5e89bb43619017efdda24645c_1
                                  @x2
                                  (FStar.Seq.Base.seq_of_list
                                   uu___519
                                   x_b53501b5e89bb43619017efdda24645c_1
                                   @x3))
                                 (FStar.Seq.Base.seq_of_list
                                  uu___519
                                  x_b53501b5e89bb43619017efdda24645c_1
                                  x_77ed06f73f2f6eb8626365b1ac69b9c0_3))
                                (FStar.Seq.Base.cons
                                 uu___519
                                 x_b53501b5e89bb43619017efdda24645c_1
                                 @x2
                                 (FStar.Seq.Base.append
                                  uu___519
                                  x_b53501b5e89bb43619017efdda24645c_1
                                  (FStar.Seq.Base.seq_of_list
                                   uu___519
                                   x_b53501b5e89bb43619017efdda24645c_1
                                   @x3)
                                  (FStar.Seq.Base.seq_of_list
                                   uu___519
                                   x_b53501b5e89bb43619017efdda24645c_1
                                   x_77ed06f73f2f6eb8626365b1ac69b9c0_3)))))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(132,12-132,39)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x8 Prims.unit)
                                  ;; def=FStar.Seq.Properties.fsti(433,31-433,60); use=FStar.FunctionalQueue.fst(132,12-132,39)
                                  (=
                                   (FStar.Seq.Base.seq_of_list
                                    uu___519
                                    x_b53501b5e89bb43619017efdda24645c_1
                                    (Prims.Cons
                                     uu___519
                                     x_b53501b5e89bb43619017efdda24645c_1
                                     @x2
                                     @x3))
                                   (FStar.Seq.Base.cons
                                    uu___519
                                    x_b53501b5e89bb43619017efdda24645c_1
                                    @x2
                                    (FStar.Seq.Base.seq_of_list
                                     uu___519
                                     x_b53501b5e89bb43619017efdda24645c_1
                                     @x3)))
                                  ;; def=FStar.Seq.Properties.fsti(434,15-434,27); use=FStar.FunctionalQueue.fst(132,12-132,39)
                                  (=
                                   (FStar.Seq.Properties.head
                                    uu___519
                                    x_b53501b5e89bb43619017efdda24645c_1
                                    (FStar.Seq.Base.seq_of_list
                                     uu___519
                                     x_b53501b5e89bb43619017efdda24645c_1
                                     (Prims.Cons
                                      uu___519
                                      x_b53501b5e89bb43619017efdda24645c_1
                                      @x2
                                      @x3)))
                                   @x2)
                                  ;; def=FStar.Seq.Properties.fsti(434,31-434,57); use=FStar.FunctionalQueue.fst(132,12-132,39)
                                  (=
                                   (FStar.Seq.Properties.tail
                                    uu___519
                                    x_b53501b5e89bb43619017efdda24645c_1
                                    (FStar.Seq.Base.seq_of_list
                                     uu___519
                                     x_b53501b5e89bb43619017efdda24645c_1
                                     (Prims.Cons
                                      uu___519
                                      x_b53501b5e89bb43619017efdda24645c_1
                                      @x2
                                      @x3)))
                                   (FStar.Seq.Base.seq_of_list
                                    uu___519
                                    x_b53501b5e89bb43619017efdda24645c_1
                                    @x3)))
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(132,12-132,39)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(132,12-132,39)
                                  (ApplyTT @x1 @x8)))
                                :qid @query.11)))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8))))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5)))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_append_seq_of_list_dist, 1)
; STATUS: unsat
