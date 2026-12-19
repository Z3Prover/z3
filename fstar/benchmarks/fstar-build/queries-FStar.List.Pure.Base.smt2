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

(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(declare-fun uu___365 () Universe)
; universe local constant
(declare-fun uu___364 () Universe)
; universe local constant
(declare-fun uu___363 () Universe)
; a1 : Type (Type)
(declare-fun x_e84591d87ea03d331739a1b1f3e07ad5_3 () Term)
; binder_x_e84591d87ea03d331739a1b1f3e07ad5_3
;;; Fact-ids: 
(assert
 (! (HasType x_e84591d87ea03d331739a1b1f3e07ad5_3 (Tm_type uu___365))
  :named binder_x_e84591d87ea03d331739a1b1f3e07ad5_3))
; a2 : Type (Type)
(declare-fun x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4 () Term)
; binder_x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
;;; Fact-ids: 
(assert
 (! (HasType x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4 (Tm_type uu___364))
  :named binder_x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4))
; b : Type (Type)
(declare-fun x_a39d271a4e821ccd58d089f80b5e4642_5 () Term)
; binder_x_a39d271a4e821ccd58d089f80b5e4642_5
;;; Fact-ids: 
(assert
 (! (HasType x_a39d271a4e821ccd58d089f80b5e4642_5 (Tm_type uu___363))
  :named binder_x_a39d271a4e821ccd58d089f80b5e4642_5))
; f : _: a1 -> _: a2 -> b (_: a1 -> _: a2 -> b)
(declare-fun x_d2e98048f79dce4a8126ba6ffddd1db9_6 () Term)
; _: a1 -> _: a2 -> b
(declare-fun Tm_arrow_fbf23c737be66c2fd60b6144619544e3 (Universe Universe Universe) Term)
; kinding_Tm_arrow_fbf23c737be66c2fd60b6144619544e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u0 @u1 @u2)
     (Tm_type (U_max (U_max @u2 @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u0 @u1 @u2)
       (Tm_type (U_max (U_max @u2 @u0) @u1))))
    :qid kinding_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
  :named kinding_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u2 @u3 @u4)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
; interpretation_Tm_arrow_fbf23c737be66c2fd60b6144619544e3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u1 @u2 @u3))
     (and
      ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 x_e84591d87ea03d331739a1b1f3e07ad5_3)
          (HasType @x5 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) x_a39d271a4e821ccd58d089f80b5e4642_5))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_fbf23c737be66c2fd60b6144619544e3.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 x_e84591d87ea03d331739a1b1f3e07ad5_3) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_fbf23c737be66c2fd60b6144619544e3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 @u1 @u2 @u3)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_fbf23c737be66c2fd60b6144619544e3))
; binder_x_d2e98048f79dce4a8126ba6ffddd1db9_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_d2e98048f79dce4a8126ba6ffddd1db9_6
   (Tm_arrow_fbf23c737be66c2fd60b6144619544e3 uu___365 uu___364 uu___363))
  :named binder_x_d2e98048f79dce4a8126ba6ffddd1db9_6))
; l1 : Prims.list a1 (Prims.list a1)
(declare-fun x_586d206c7014e2d48efecb73affc238d_7 () Term)
; binder_x_586d206c7014e2d48efecb73affc238d_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_586d206c7014e2d48efecb73affc238d_7
   (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3))
  :named binder_x_586d206c7014e2d48efecb73affc238d_7))
; l2 : Prims.list a2 (Prims.list a2)
(declare-fun x_eba340af1022f6efbba293640db5ba1a_8 () Term)
; binder_x_eba340af1022f6efbba293640db5ba1a_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_eba340af1022f6efbba293640db5ba1a_8
   (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4))
  :named binder_x_eba340af1022f6efbba293640db5ba1a_8))
; _: a1 -> _: a2 -> b
(declare-fun
 Tm_arrow_012470824ab19129aecd2cb1216596d1
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-24,20); use=FStar.List.Pure.Base.fst(25,6-25,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u5 @u3) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u5 @u3) @u4))))
    :qid kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1))
  :named kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-24,20); use=FStar.List.Pure.Base.fst(25,6-25,19)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_012470824ab19129aecd2cb1216596d1))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_012470824ab19129aecd2cb1216596d1))
; interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-24,20); use=FStar.List.Pure.Base.fst(25,6-25,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.List.Pure.Base.fst(24,11-24,20); use=FStar.List.Pure.Base.fst(25,6-25,19)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(24,11-24,20); use=FStar.List.Pure.Base.fst(25,6-25,19)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1))
(declare-fun Tm_refine_ae60394207739071e27388b69be32a1f (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(27,3-35,49); use=FStar.List.Pure.Base.fst(27,3-35,49)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_ae60394207739071e27388b69be32a1f @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_ae60394207739071e27388b69be32a1f @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ae60394207739071e27388b69be32a1f))
  :named refinement_kinding_Tm_refine_ae60394207739071e27388b69be32a1f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(27,3-35,49); use=FStar.List.Pure.Base.fst(27,3-35,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae60394207739071e27388b69be32a1f @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x6))
      ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
      ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
      (Valid
       ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
       (Prims.precedes
        @u3
        @u3
        (Prims.list @u3 @x4)
        (Prims.list @u3 x_e84591d87ea03d331739a1b1f3e07ad5_3)
        @x5
        x_586d206c7014e2d48efecb73affc238d_7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_ae60394207739071e27388b69be32a1f @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_ae60394207739071e27388b69be32a1f))
  :named refinement_interpretation_Tm_refine_ae60394207739071e27388b69be32a1f))
; haseq for Tm_refine_ae60394207739071e27388b69be32a1f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(27,3-35,49); use=FStar.List.Pure.Base.fst(27,3-35,49)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ae60394207739071e27388b69be32a1f @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_ae60394207739071e27388b69be32a1f @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_ae60394207739071e27388b69be32a1f))
  :named haseqTm_refine_ae60394207739071e27388b69be32a1f))
(declare-fun
 FStar.List.Pure.Base.map2
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)


(declare-fun Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named refinement_kinding_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x3))
     (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named refinement_interpretation_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
; haseq for Tm_refine_e6a20897af47cb4788e2c962b52b1dc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1))))
    :qid haseqTm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named haseqTm_refine_e6a20897af47cb4788e2c962b52b1dc6))
; f: (_: a1 -> _: a2 -> b) -> l1: list a1 -> l2: list a2 {l1 << l1} -> Pure (list b)
(declare-fun Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 (Universe Universe Universe) Term)
; kinding_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
  :named kinding_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u2 @u3 @u4)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
; interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u1 @u2 @u3))
     (and
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(32,8-32,12)
          (= (FStar.List.Tot.Base.length @u1 @x4 @x8) (FStar.List.Tot.Base.length @u2 @x5 @x9))
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x4 @x5 @x6 @u1 @u2 @u3))
          (HasType @x8 (Prims.list @u1 @x4))
          (HasType @x9 (Tm_refine_ae60394207739071e27388b69be32a1f @u2 @u1 @x4 @x8 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9)
          (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u3 @x6)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8) @x9))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.2))
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.3))
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.4))
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x4 @x5 @x6 @u1 @u2 @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.5))
      ;; def=FStar.List.Pure.Base.fst(24,11-35,49); use=FStar.List.Pure.Base.fst(25,6-35,49)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x4 @x5 @x6 @u1 @u2 @u3))
          (HasType @x8 (Prims.list @u1 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u1 @u2 @u3)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887))
(declare-fun FStar.List.Pure.Base.map2@tok (Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.List.Pure.Base.map2@tok @u0 @u1 @u2) @x3) @x4) @x5)
          @x6)
         @x7)
        @x8)
       (FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.List.Pure.Base.map2@tok @u0 @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x7)
         @x8))
      :pattern ((FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.List.Pure.Base.map2.1))
    :pattern ((FStar.List.Pure.Base.map2@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.List.Pure.Base.map2))
  :named token_correspondence_FStar.List.Pure.Base.map2))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.List.Pure.Base.map2@tok @u0 @u1 @u2)
     (Tm_arrow_980ab9f093a5cc565a61e4dd7bbcc887 @u0 @u1 @u2))
    :pattern ((FStar.List.Pure.Base.map2@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.List.Pure.Base.map2))
  :named function_token_typing_FStar.List.Pure.Base.map2))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(32,8-32,12)
      (= (FStar.List.Tot.Base.length @u0 @x3 @x7) (FStar.List.Tot.Base.length @u1 @x4 @x8))
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x3 @x4 @x5 @u0 @u1 @u2))
      (HasType @x7 (Prims.list @u0 @x3))
      (HasType @x8 (Tm_refine_ae60394207739071e27388b69be32a1f @u1 @u0 @x3 @x7 @x4)))
     (HasType
      (FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x5)))
    :pattern ((FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.List.Pure.Base.map2))
  :named typing_FStar.List.Pure.Base.map2))
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post (Prims.list b)).
;   FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;   (forall (pure_result: Prims.list b). p pure_result) ==>
;   (forall (k: Prims.pure_post (Prims.list b)).
;       (forall (x: Prims.list b). {:pattern Prims.guard_free (k x)}
;           (x ==
;             (match l1, l2 with
;               | [], [] -> []
;               | x1 :: xs1, x2 :: xs2 -> f x1 x2 :: FStar.List.Pure.Base.map2 f xs1 xs2) ==>
;             (forall (return_val: Prims.list b). return_val == x ==> p return_val)) ==>
;           k x) ==>
;       (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;         Prims.l_False) /\
;       ((l1, l2) == ([], []) ==> (forall (any_result: Prims.list b). k any_result)) /\
;       (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;         (forall (b: a1) (b: Prims.list a1) (b: a2) (b: Prims.list a2).
;             (l1, l2) == (b :: b, b :: b) ==>
;             b << l1 /\
;             (forall (any_result: Prims.list a2).
;                 b == any_result ==>
;                 FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b /\
;                 (forall (pure_result: Prims.list b).
;                     FStar.List.Pure.Base.map2 f b b == pure_result ==>
;                     (forall (any_result: Prims.list b). k any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map2’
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
   ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post uu___363 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5)))
       ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(33,2-35,49)
       (=
        (FStar.List.Tot.Base.length
         uu___365
         x_e84591d87ea03d331739a1b1f3e07ad5_3
         x_586d206c7014e2d48efecb73affc238d_7)
        (FStar.List.Tot.Base.length
         uu___364
         x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
         x_eba340af1022f6efbba293640db5ba1a_8))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(33,2-35,49)
       (forall ((@x1 Term))
        (! (implies
          (or label_1 (HasType @x1 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5)))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(33,2-35,49)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(33,2-35,49)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(33,2-35,49)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(33,2-35,49)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Base.fst(33,2-35,49)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType
           @x1
           (Prims.pure_post uu___363 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5)))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Base.fst(33,2-35,49)
          (forall ((@x2 Term))
           (! (implies
             (implies
              ;; def=FStar.List.Pure.Base.fst(28,9-35,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
              (=
               @x2
               (let
                 ((@lb3
                   (FStar.Pervasives.Native.Mktuple2
                    uu___365
                    uu___364
                    (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                    (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                    x_586d206c7014e2d48efecb73affc238d_7
                    x_eba340af1022f6efbba293640db5ba1a_8)))
                (ite
                 (and
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                 (Prims.Nil uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5)
                 (ite
                  (and
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                  (Prims.Cons
                   uu___363
                   x_a39d271a4e821ccd58d089f80b5e4642_5
                   (ApplyTT
                    (ApplyTT
                     x_d2e98048f79dce4a8126ba6ffddd1db9_6
                     (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)))
                    (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))
                   (FStar.List.Pure.Base.map2
                    uu___365
                    uu___364
                    uu___363
                    x_e84591d87ea03d331739a1b1f3e07ad5_3
                    x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
                    x_a39d271a4e821ccd58d089f80b5e4642_5
                    x_d2e98048f79dce4a8126ba6ffddd1db9_6
                    (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
                    (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
                  Tm_unit))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x0 @x3)))
                :qid @query.4)))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Base.fst(33,2-35,49)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Base.fst(33,2-35,49)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Base.fst(33,2-35,49)
         (and
          (implies
           ;; def=FStar.List.Pure.Base.fst(34,4-35,20); use=FStar.List.Pure.Base.fst(34,4-35,20)
           (and
            ;; def=FStar.List.Pure.Base.fst(34,4-34,10); use=FStar.List.Pure.Base.fst(34,4-34,10)
            (not
             ;; def=FStar.List.Pure.Base.fst(34,4-34,10); use=FStar.List.Pure.Base.fst(34,4-34,10)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___365
                x_e84591d87ea03d331739a1b1f3e07ad5_3
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___365
                  uu___364
                  (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                  (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                  x_586d206c7014e2d48efecb73affc238d_7
                  x_eba340af1022f6efbba293640db5ba1a_8))))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___364
                x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___365
                  uu___364
                  (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                  (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                  x_586d206c7014e2d48efecb73affc238d_7
                  x_eba340af1022f6efbba293640db5ba1a_8))))))
            ;; def=FStar.List.Pure.Base.fst(35,4-35,20); use=FStar.List.Pure.Base.fst(35,4-35,20)
            (not
             ;; def=FStar.List.Pure.Base.fst(35,4-35,20); use=FStar.List.Pure.Base.fst(35,4-35,20)
             (and
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___365
                x_e84591d87ea03d331739a1b1f3e07ad5_3
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___365
                  uu___364
                  (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                  (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                  x_586d206c7014e2d48efecb73affc238d_7
                  x_eba340af1022f6efbba293640db5ba1a_8))))
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___364
                x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
                (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 (FStar.Pervasives.Native.Mktuple2
                  uu___365
                  uu___364
                  (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                  (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                  x_586d206c7014e2d48efecb73affc238d_7
                  x_eba340af1022f6efbba293640db5ba1a_8)))))))
           label_2)
          (implies
           ;; def=FStar.List.Pure.Base.fst(33,8-34,10); use=FStar.List.Pure.Base.fst(33,8-34,10)
           (=
            (FStar.Pervasives.Native.Mktuple2
             uu___365
             uu___364
             (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
             (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
             x_586d206c7014e2d48efecb73affc238d_7
             x_eba340af1022f6efbba293640db5ba1a_8)
            (FStar.Pervasives.Native.Mktuple2
             uu___365
             uu___364
             (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
             (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
             (Prims.Nil uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
             (Prims.Nil uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5))
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Base.fst(33,2-35,49)
           (not
            ;; def=FStar.List.Pure.Base.fst(34,4-34,10); use=FStar.List.Pure.Base.fst(34,4-34,10)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___365
               x_e84591d87ea03d331739a1b1f3e07ad5_3
               (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                uu___365
                uu___364
                (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                (FStar.Pervasives.Native.Mktuple2
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 x_586d206c7014e2d48efecb73affc238d_7
                 x_eba340af1022f6efbba293640db5ba1a_8))))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___364
               x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
               (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                uu___365
                uu___364
                (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                (FStar.Pervasives.Native.Mktuple2
                 uu___365
                 uu___364
                 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                 x_586d206c7014e2d48efecb73affc238d_7
                 x_eba340af1022f6efbba293640db5ba1a_8))))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_e84591d87ea03d331739a1b1f3e07ad5_3)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(33,2-35,49)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4))
                        ;; def=FStar.List.Pure.Base.fst(33,8-35,20); use=FStar.List.Pure.Base.fst(33,8-35,20)
                        (=
                         (FStar.Pervasives.Native.Mktuple2
                          uu___365
                          uu___364
                          (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                          (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                          x_586d206c7014e2d48efecb73affc238d_7
                          x_eba340af1022f6efbba293640db5ba1a_8)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___365
                          uu___364
                          (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                          (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4)
                          (Prims.Cons uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3 @x2 @x3)
                          (Prims.Cons uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4 @x4 @x5))))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Base.fst(33,2-35,49)
                       (and
                        ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(35,46-35,49)
                        (or
                         label_3
                         ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(35,46-35,49)
                         (Valid
                          ;; def=FStar.List.Pure.Base.fst(33,2-35,49); use=FStar.List.Pure.Base.fst(35,46-35,49)
                          (Prims.precedes
                           uu___365
                           uu___365
                           (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                           (Prims.list uu___365 x_e84591d87ea03d331739a1b1f3e07ad5_3)
                           @x3
                           x_586d206c7014e2d48efecb73affc238d_7)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Prims.list uu___364 x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4))
                            ;; def=FStar.List.Pure.Base.fst(27,3-35,20); use=FStar.List.Pure.Base.fst(33,2-35,49)
                            (= @x5 @x6))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Base.fst(35,35-35,39)
                           (and
                            ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(35,35-35,39)
                            (or
                             label_4
                             ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(35,35-35,39)
                             (=
                              (FStar.List.Tot.Base.length
                               uu___365
                               x_e84591d87ea03d331739a1b1f3e07ad5_3
                               @x3)
                              (FStar.List.Tot.Base.length
                               uu___364
                               x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
                               @x5)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(35,35-35,39)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5))
                                ;; def=Prims.fst(578,20-578,22); use=FStar.List.Pure.Base.fst(33,2-35,49)
                                (=
                                 (FStar.List.Pure.Base.map2
                                  uu___365
                                  uu___364
                                  uu___363
                                  x_e84591d87ea03d331739a1b1f3e07ad5_3
                                  x_bb6cb9307fd3b62d2cdb0ba00a89b24f_4
                                  x_a39d271a4e821ccd58d089f80b5e4642_5
                                  x_d2e98048f79dce4a8126ba6ffddd1db9_6
                                  @x3
                                  @x5)
                                 @x7))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType
                                   @x8
                                   (Prims.list uu___363 x_a39d271a4e821ccd58d089f80b5e4642_5))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(33,2-35,49)
                                   (ApplyTT @x1 @x8)))
                                 :qid @query.12)))
                              :qid @query.11))))
                          :qid @query.10))))
                      :qid @query.9)))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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

; QUERY ID: (FStar.List.Pure.Base.map2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___1
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___2
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___3
 (Universe Universe Universe Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 (Universe Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
; haseq for Tm_refine_e6a20897af47cb4788e2c962b52b1dc6
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1))))
    :qid haseqTm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named haseqTm_refine_e6a20897af47cb4788e2c962b52b1dc6))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_1 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_2 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_3 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
; refinement_interpretation
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x3))
     (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named refinement_interpretation_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
; refinement kinding
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(28,9-28,17); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
  :named refinement_kinding_Tm_refine_e6a20897af47cb4788e2c962b52b1dc6))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___512 () Universe)
; universe local constant
(declare-fun uu___511 () Universe)
; universe local constant
(declare-fun uu___510 () Universe)
; universe local constant
(declare-fun uu___509 () Universe)
; a1 : Type (Type)
(declare-fun x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4 () Term)
; binder_x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
;;; Fact-ids: 
(assert
 (! (HasType x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4 (Tm_type uu___512))
  :named binder_x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4))
; a2 : Type (Type)
(declare-fun x_94fd74ae116a0cb948d5f982b8e6b851_5 () Term)
; binder_x_94fd74ae116a0cb948d5f982b8e6b851_5
;;; Fact-ids: 
(assert
 (! (HasType x_94fd74ae116a0cb948d5f982b8e6b851_5 (Tm_type uu___511))
  :named binder_x_94fd74ae116a0cb948d5f982b8e6b851_5))
; a3 : Type (Type)
(declare-fun x_dee1fce55d98a941bb0866fd9c109a94_6 () Term)
; binder_x_dee1fce55d98a941bb0866fd9c109a94_6
;;; Fact-ids: 
(assert
 (! (HasType x_dee1fce55d98a941bb0866fd9c109a94_6 (Tm_type uu___510))
  :named binder_x_dee1fce55d98a941bb0866fd9c109a94_6))
; b : Type (Type)
(declare-fun x_e3b9a19714f23ffb6b8593ffca33be5c_7 () Term)
; binder_x_e3b9a19714f23ffb6b8593ffca33be5c_7
;;; Fact-ids: 
(assert
 (! (HasType x_e3b9a19714f23ffb6b8593ffca33be5c_7 (Tm_type uu___509))
  :named binder_x_e3b9a19714f23ffb6b8593ffca33be5c_7))
; f : _: a1 -> _: a2 -> _: a3 -> b (_: a1 -> _: a2 -> _: a3 -> b)
(declare-fun x_936d540981d0ecc2408d5ded9de4f7c6_8 () Term)
; _: a1 -> _: a2 -> _: a3 -> b
(declare-fun Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d (Universe Universe Universe Universe) Term)
; kinding_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u0 @u1 @u2 @u3)
     (Tm_type (U_max (U_max (U_max @u3 @u0) @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u0 @u1 @u2 @u3)
       (Tm_type (U_max (U_max (U_max @u3 @u0) @u1) @u2))))
    :qid kinding_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
  :named kinding_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u2 @u3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u2 @u3 @u4 @u5)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
; interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
          (HasType @x6 x_94fd74ae116a0cb948d5f982b8e6b851_5)
          (HasType @x7 x_dee1fce55d98a941bb0866fd9c109a94_6))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) x_e3b9a19714f23ffb6b8593ffca33be5c_7))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d.2))
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
          (HasType @x6 x_94fd74ae116a0cb948d5f982b8e6b851_5))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d @u1 @u2 @u3 @u4)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d))
; binder_x_936d540981d0ecc2408d5ded9de4f7c6_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_936d540981d0ecc2408d5ded9de4f7c6_8
   (Tm_arrow_b8ea74b0642b2f74f047293eedc06e3d uu___512 uu___511 uu___510 uu___509))
  :named binder_x_936d540981d0ecc2408d5ded9de4f7c6_8))
; l1 : Prims.list a1 (Prims.list a1)
(declare-fun x_7585e8c04a5b6be9fd1d94f078ec835e_9 () Term)
; binder_x_7585e8c04a5b6be9fd1d94f078ec835e_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_7585e8c04a5b6be9fd1d94f078ec835e_9
   (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4))
  :named binder_x_7585e8c04a5b6be9fd1d94f078ec835e_9))
; l2 : Prims.list a2 (Prims.list a2)
(declare-fun x_14ac61c257232e7319939f43225e50f1_10 () Term)
; binder_x_14ac61c257232e7319939f43225e50f1_10
;;; Fact-ids: 
(assert
 (! (HasType
   x_14ac61c257232e7319939f43225e50f1_10
   (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5))
  :named binder_x_14ac61c257232e7319939f43225e50f1_10))
; l3 : Prims.list a3 (Prims.list a3)
(declare-fun x_30ab6414af6c1cd705a43d0138a10416_11 () Term)
; binder_x_30ab6414af6c1cd705a43d0138a10416_11
;;; Fact-ids: 
(assert
 (! (HasType
   x_30ab6414af6c1cd705a43d0138a10416_11
   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6))
  :named binder_x_30ab6414af6c1cd705a43d0138a10416_11))
; _: a1 -> _: a2 -> _: a3 -> b
(declare-fun
 Tm_arrow_8f249154208eb63d20e7f6017168920f
 (Term Term Term Term Universe Universe Universe Universe)
 Term)
; kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_8f249154208eb63d20e7f6017168920f @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max (U_max @u7 @u4) @u5) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_8f249154208eb63d20e7f6017168920f @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max (U_max @u7 @u4) @u5) @u6))))
    :qid kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f))
  :named kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_8f249154208eb63d20e7f6017168920f @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_8f249154208eb63d20e7f6017168920f @x2 @x3 @x4 @x5 @u6 @u7 @u8 @u9)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_8f249154208eb63d20e7f6017168920f))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_8f249154208eb63d20e7f6017168920f))
; interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8))
     (and
      ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.2))
      ;; def=FStar.List.Pure.Base.fst(40,11-40,24); use=FStar.List.Pure.Base.fst(41,6-41,25)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f))
(declare-fun Tm_refine_97c095f6a3b45bb19c9847cbc35a922a (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(44,3-54,65); use=FStar.List.Pure.Base.fst(44,3-54,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_97c095f6a3b45bb19c9847cbc35a922a))
  :named refinement_kinding_Tm_refine_97c095f6a3b45bb19c9847cbc35a922a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(44,3-54,65); use=FStar.List.Pure.Base.fst(44,3-54,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x6))
      ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(52,2-54,65)
      ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(52,2-54,65)
      (Valid
       ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(52,2-54,65)
       (Prims.precedes
        @u3
        @u3
        (Prims.list @u3 @x4)
        (Prims.list @u3 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
        @x5
        x_7585e8c04a5b6be9fd1d94f078ec835e_9))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_97c095f6a3b45bb19c9847cbc35a922a))
  :named refinement_interpretation_Tm_refine_97c095f6a3b45bb19c9847cbc35a922a))
; haseq for Tm_refine_97c095f6a3b45bb19c9847cbc35a922a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(44,3-54,65); use=FStar.List.Pure.Base.fst(44,3-54,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x4))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_97c095f6a3b45bb19c9847cbc35a922a))
  :named haseqTm_refine_97c095f6a3b45bb19c9847cbc35a922a))
(declare-fun
 FStar.List.Pure.Base.map3
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)



; f: (_: a1 -> _: a2 -> _: a3 -> b) -> l1: list a1 -> l2: list a2 -> l3: list a3 {l1 << l1}   -> Pure (list b)
(declare-fun Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 (Universe Universe Universe Universe) Term)
; kinding_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u0 @u1 @u2 @u3)
     (Tm_type (U_max (U_max (U_max (U_succ @u3) (U_succ @u0)) (U_succ @u1)) (U_succ @u2))))
    :pattern
     ((HasType
       (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u0 @u1 @u2 @u3)
       (Tm_type (U_max (U_max (U_max (U_succ @u3) (U_succ @u0)) (U_succ @u1)) (U_succ @u2)))))
    :qid kinding_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
  :named kinding_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u2 @u3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u2 @u3 @u4 @u5)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
; interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u1 @u2 @u3 @u4))
     (and
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall
        ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
       (! (implies
         (and
          ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(51,8-51,12)
          (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u2 @x6 @x11))
          ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(51,8-51,12)
          (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u3 @x7 @x12))
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4))
          (HasType @x10 (Prims.list @u1 @x5))
          (HasType @x11 (Prims.list @u2 @x6))
          (HasType @x12 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u3 @u1 @x5 @x10 @x7)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10)
            @x11)
           @x12)
          (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u4 @x8)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10)
            @x11)
           @x12))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.2))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.3))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 (Tm_type @u1)) (HasType @x6 (Tm_type @u2)) (HasType @x7 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.4))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.5))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.6))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4))
          (HasType @x10 (Prims.list @u1 @x5)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.7))
      ;; def=FStar.List.Pure.Base.fst(40,11-54,65); use=FStar.List.Pure.Base.fst(41,6-54,65)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_type @u1))
          (HasType @x6 (Tm_type @u2))
          (HasType @x7 (Tm_type @u3))
          (HasType @x8 (Tm_type @u4))
          (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4))
          (HasType @x10 (Prims.list @u1 @x5))
          (HasType @x11 (Prims.list @u2 @x6)))
         (IsTotFun
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10)
           @x11)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8) @x9) @x10)
           @x11))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6.8))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u1 @u2 @u3 @u4)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_9e5cf5d40dd866be518e636e321b76c6))
(declare-fun FStar.List.Pure.Base.map3@tok (Universe Universe Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
    (forall
      ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (FStar.List.Pure.Base.map3@tok @u0 @u1 @u2 @u3) @x4) @x5) @x6)
            @x7)
           @x8)
          @x9)
         @x10)
        @x11)
       (FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.List.Pure.Base.map3@tok @u0 @u1 @u2 @u3) @x4) @x5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11))
      :pattern ((FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
      :qid token_correspondence_FStar.List.Pure.Base.map3.1))
    :pattern ((FStar.List.Pure.Base.map3@tok @u0 @u1 @u2 @u3))
    :qid token_correspondence_FStar.List.Pure.Base.map3))
  :named token_correspondence_FStar.List.Pure.Base.map3))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (FStar.List.Pure.Base.map3@tok @u0 @u1 @u2 @u3)
     (Tm_arrow_9e5cf5d40dd866be518e636e321b76c6 @u0 @u1 @u2 @u3))
    :pattern ((FStar.List.Pure.Base.map3@tok @u0 @u1 @u2 @u3))
    :qid function_token_typing_FStar.List.Pure.Base.map3))
  :named function_token_typing_FStar.List.Pure.Base.map3))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (and
      ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u0 @x4 @x9) (FStar.List.Tot.Base.length @u1 @x5 @x10))
      ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u0 @x4 @x9) (FStar.List.Tot.Base.length @u2 @x6 @x11))
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x4 @x5 @x6 @x7 @u0 @u1 @u2 @u3))
      (HasType @x9 (Prims.list @u0 @x4))
      (HasType @x10 (Prims.list @u1 @x5))
      (HasType @x11 (Tm_refine_97c095f6a3b45bb19c9847cbc35a922a @u2 @u0 @x4 @x9 @x6)))
     (HasType
      (FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u3 @x7)))
    :pattern ((FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid typing_FStar.List.Pure.Base.map3))
  :named typing_FStar.List.Pure.Base.map3))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post (Prims.list b)).
;   FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;   FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l3 /\
;   (forall (pure_result: Prims.list b). p pure_result) ==>
;   (forall (k: Prims.pure_post (Prims.list b)).
;       (forall (x: Prims.list b). {:pattern Prims.guard_free (k x)}
;           (x ==
;             (match l1, l2, l3 with
;               | [], [], [] -> []
;               | x1 :: xs1, x2 :: xs2, x3 :: xs3 ->
;                 f x1 x2 x3 :: FStar.List.Pure.Base.map3 f xs1 xs2 xs3) ==>
;             (forall (return_val: Prims.list b). return_val == x ==> p return_val)) ==>
;           k x) ==>
;       (~(Nil? (l1, l2, l3)._1 && Nil? (l1, l2, l3)._2 && Nil? (l1, l2, l3)._3) /\
;         ~(Cons? (l1, l2, l3)._1 && Cons? (l1, l2, l3)._2 && Cons? (l1, l2, l3)._3) ==>
;         Prims.l_False) /\
;       ((l1, l2, l3) == ([], [], []) ==> (forall (any_result: Prims.list b). k any_result)) /\
;       (~(Nil? (l1, l2, l3)._1 && Nil? (l1, l2, l3)._2 && Nil? (l1, l2, l3)._3) ==>
;         (forall (b: a1) (b: Prims.list a1) (b: a2) (b: Prims.list a2) (b: a3) (b: Prims.list a3).
;             (l1, l2, l3) == (b :: b, b :: b, b :: b) ==>
;             b << l1 /\
;             (forall (any_result: Prims.list a3).
;                 b == any_result ==>
;                 FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b /\
;                 FStar.List.Tot.Base.length b == FStar.List.Tot.Base.length b /\
;                 (forall (pure_result: Prims.list b).
;                     FStar.List.Pure.Base.map3 f b b b == pure_result ==>
;                     (forall (any_result: Prims.list b). k any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec map3’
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
   ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(52,2-54,65)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post uu___509 (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7)))
       ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(52,2-54,65)
       (=
        (FStar.List.Tot.Base.length
         uu___512
         x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
         x_7585e8c04a5b6be9fd1d94f078ec835e_9)
        (FStar.List.Tot.Base.length
         uu___511
         x_94fd74ae116a0cb948d5f982b8e6b851_5
         x_14ac61c257232e7319939f43225e50f1_10))
       ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(52,2-54,65)
       (=
        (FStar.List.Tot.Base.length
         uu___512
         x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
         x_7585e8c04a5b6be9fd1d94f078ec835e_9)
        (FStar.List.Tot.Base.length
         uu___510
         x_dee1fce55d98a941bb0866fd9c109a94_6
         x_30ab6414af6c1cd705a43d0138a10416_11))
       ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(52,2-54,65)
       (forall ((@x1 Term))
        (! (implies
          (or label_1 (HasType @x1 (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7)))
          ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(52,2-54,65)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(52,2-54,65)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(52,2-54,65)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(52,2-54,65)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Base.fst(52,2-54,65)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType
           @x1
           (Prims.pure_post uu___509 (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7)))
          ;; def=Prims.fst(368,4-368,99); use=FStar.List.Pure.Base.fst(52,2-54,65)
          (forall ((@x2 Term))
           (! (implies
             (implies
              ;; def=FStar.List.Pure.Base.fst(45,9-54,65); use=FStar.List.Pure.Base.fst(52,2-54,65)
              (=
               @x2
               (let
                 ((@lb3
                   (FStar.Pervasives.Native.Mktuple3
                    uu___512
                    uu___511
                    uu___510
                    (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                    (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                    (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                    x_7585e8c04a5b6be9fd1d94f078ec835e_9
                    x_14ac61c257232e7319939f43225e50f1_10
                    x_30ab6414af6c1cd705a43d0138a10416_11)))
                (ite
                 (and
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_1 @lb3))
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_2 @lb3))
                  (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_3 @lb3)))
                 (Prims.Nil uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7)
                 (ite
                  (and
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_1 @lb3))
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_2 @lb3))
                   (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_3 @lb3)))
                  (Prims.Cons
                   uu___509
                   x_e3b9a19714f23ffb6b8593ffca33be5c_7
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      x_936d540981d0ecc2408d5ded9de4f7c6_8
                      (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_1 @lb3)))
                     (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_2 @lb3)))
                    (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_3 @lb3)))
                   (FStar.List.Pure.Base.map3
                    uu___512
                    uu___511
                    uu___510
                    uu___509
                    x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                    x_94fd74ae116a0cb948d5f982b8e6b851_5
                    x_dee1fce55d98a941bb0866fd9c109a94_6
                    x_e3b9a19714f23ffb6b8593ffca33be5c_7
                    x_936d540981d0ecc2408d5ded9de4f7c6_8
                    (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_1 @lb3))
                    (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_2 @lb3))
                    (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_3 @lb3))))
                  Tm_unit))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x0 @x3)))
                :qid @query.4)))
             ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Base.fst(52,2-54,65)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.List.Pure.Base.fst(52,2-54,65)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Base.fst(52,2-54,65)
         (and
          (implies
           ;; def=FStar.List.Pure.Base.fst(53,4-54,29); use=FStar.List.Pure.Base.fst(53,4-54,29)
           (and
            ;; def=FStar.List.Pure.Base.fst(53,4-53,14); use=FStar.List.Pure.Base.fst(53,4-53,14)
            (not
             ;; def=FStar.List.Pure.Base.fst(53,4-53,14); use=FStar.List.Pure.Base.fst(53,4-53,14)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Prims.uu___is_Nil
                 uu___512
                 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  (FStar.Pervasives.Native.Mktuple3
                   uu___512
                   uu___511
                   uu___510
                   (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                   (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                   x_7585e8c04a5b6be9fd1d94f078ec835e_9
                   x_14ac61c257232e7319939f43225e50f1_10
                   x_30ab6414af6c1cd705a43d0138a10416_11)))
                (Prims.uu___is_Nil
                 uu___511
                 x_94fd74ae116a0cb948d5f982b8e6b851_5
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  (FStar.Pervasives.Native.Mktuple3
                   uu___512
                   uu___511
                   uu___510
                   (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                   (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                   x_7585e8c04a5b6be9fd1d94f078ec835e_9
                   x_14ac61c257232e7319939f43225e50f1_10
                   x_30ab6414af6c1cd705a43d0138a10416_11)))))
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___510
                x_dee1fce55d98a941bb0866fd9c109a94_6
                (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                 uu___512
                 uu___511
                 uu___510
                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                 (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                 (FStar.Pervasives.Native.Mktuple3
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  x_7585e8c04a5b6be9fd1d94f078ec835e_9
                  x_14ac61c257232e7319939f43225e50f1_10
                  x_30ab6414af6c1cd705a43d0138a10416_11))))))
            ;; def=FStar.List.Pure.Base.fst(54,4-54,29); use=FStar.List.Pure.Base.fst(54,4-54,29)
            (not
             ;; def=FStar.List.Pure.Base.fst(54,4-54,29); use=FStar.List.Pure.Base.fst(54,4-54,29)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Prims.uu___is_Cons
                 uu___512
                 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  (FStar.Pervasives.Native.Mktuple3
                   uu___512
                   uu___511
                   uu___510
                   (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                   (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                   x_7585e8c04a5b6be9fd1d94f078ec835e_9
                   x_14ac61c257232e7319939f43225e50f1_10
                   x_30ab6414af6c1cd705a43d0138a10416_11)))
                (Prims.uu___is_Cons
                 uu___511
                 x_94fd74ae116a0cb948d5f982b8e6b851_5
                 (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  (FStar.Pervasives.Native.Mktuple3
                   uu___512
                   uu___511
                   uu___510
                   (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                   (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                   x_7585e8c04a5b6be9fd1d94f078ec835e_9
                   x_14ac61c257232e7319939f43225e50f1_10
                   x_30ab6414af6c1cd705a43d0138a10416_11)))))
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___510
                x_dee1fce55d98a941bb0866fd9c109a94_6
                (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                 uu___512
                 uu___511
                 uu___510
                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                 (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                 (FStar.Pervasives.Native.Mktuple3
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  x_7585e8c04a5b6be9fd1d94f078ec835e_9
                  x_14ac61c257232e7319939f43225e50f1_10
                  x_30ab6414af6c1cd705a43d0138a10416_11)))))))
           label_2)
          (implies
           ;; def=FStar.List.Pure.Base.fst(52,8-53,14); use=FStar.List.Pure.Base.fst(52,8-53,14)
           (=
            (FStar.Pervasives.Native.Mktuple3
             uu___512
             uu___511
             uu___510
             (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
             (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
             (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
             x_7585e8c04a5b6be9fd1d94f078ec835e_9
             x_14ac61c257232e7319939f43225e50f1_10
             x_30ab6414af6c1cd705a43d0138a10416_11)
            (FStar.Pervasives.Native.Mktuple3
             uu___512
             uu___511
             uu___510
             (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
             (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
             (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
             (Prims.Nil uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
             (Prims.Nil uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
             (Prims.Nil uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7))
              ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.List.Pure.Base.fst(52,2-54,65)
           (not
            ;; def=FStar.List.Pure.Base.fst(53,4-53,14); use=FStar.List.Pure.Base.fst(53,4-53,14)
            (and
             (BoxBool_proj_0
              (Prims.op_AmpAmp
               (Prims.uu___is_Nil
                uu___512
                x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                 uu___512
                 uu___511
                 uu___510
                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                 (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                 (FStar.Pervasives.Native.Mktuple3
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  x_7585e8c04a5b6be9fd1d94f078ec835e_9
                  x_14ac61c257232e7319939f43225e50f1_10
                  x_30ab6414af6c1cd705a43d0138a10416_11)))
               (Prims.uu___is_Nil
                uu___511
                x_94fd74ae116a0cb948d5f982b8e6b851_5
                (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                 uu___512
                 uu___511
                 uu___510
                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                 (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                 (FStar.Pervasives.Native.Mktuple3
                  uu___512
                  uu___511
                  uu___510
                  (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                  (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                  (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                  x_7585e8c04a5b6be9fd1d94f078ec835e_9
                  x_14ac61c257232e7319939f43225e50f1_10
                  x_30ab6414af6c1cd705a43d0138a10416_11)))))
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___510
               x_dee1fce55d98a941bb0866fd9c109a94_6
               (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                uu___512
                uu___511
                uu___510
                (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                (FStar.Pervasives.Native.Mktuple3
                 uu___512
                 uu___511
                 uu___510
                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                 (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                 x_7585e8c04a5b6be9fd1d94f078ec835e_9
                 x_14ac61c257232e7319939f43225e50f1_10
                 x_30ab6414af6c1cd705a43d0138a10416_11))))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
              ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
                 (forall ((@x4 Term))
                  (! (implies
                    (HasType @x4 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5))
                       ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
                       (forall ((@x6 Term))
                        (! (implies
                          (HasType @x6 x_dee1fce55d98a941bb0866fd9c109a94_6)
                          ;; def=Prims.fst(381,28-381,49); use=FStar.List.Pure.Base.fst(52,2-54,65)
                          (forall ((@x7 Term))
                           (! (implies
                             (and
                              (HasType
                               @x7
                               (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6))
                              ;; def=FStar.List.Pure.Base.fst(52,8-54,29); use=FStar.List.Pure.Base.fst(52,8-54,29)
                              (=
                               (FStar.Pervasives.Native.Mktuple3
                                uu___512
                                uu___511
                                uu___510
                                (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                                (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                                (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                                x_7585e8c04a5b6be9fd1d94f078ec835e_9
                                x_14ac61c257232e7319939f43225e50f1_10
                                x_30ab6414af6c1cd705a43d0138a10416_11)
                               (FStar.Pervasives.Native.Mktuple3
                                uu___512
                                uu___511
                                uu___510
                                (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                                (Prims.list uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5)
                                (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6)
                                (Prims.Cons uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4 @x2 @x3)
                                (Prims.Cons uu___511 x_94fd74ae116a0cb948d5f982b8e6b851_5 @x4 @x5)
                                (Prims.Cons uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6 @x6 @x7))))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.List.Pure.Base.fst(52,2-54,65)
                             (and
                              ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(54,62-54,65)
                              (or
                               label_3
                               ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(54,62-54,65)
                               (Valid
                                ;; def=FStar.List.Pure.Base.fst(52,2-54,65); use=FStar.List.Pure.Base.fst(54,62-54,65)
                                (Prims.precedes
                                 uu___512
                                 uu___512
                                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                                 (Prims.list uu___512 x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4)
                                 @x3
                                 x_7585e8c04a5b6be9fd1d94f078ec835e_9)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
                              (forall ((@x8 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x8
                                   (Prims.list uu___510 x_dee1fce55d98a941bb0866fd9c109a94_6))
                                  ;; def=FStar.List.Pure.Base.fst(44,3-54,29); use=FStar.List.Pure.Base.fst(52,2-54,65)
                                  (= @x7 @x8))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                 (and
                                  ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                  (or
                                   label_4
                                   ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                   (=
                                    (FStar.List.Tot.Base.length
                                     uu___512
                                     x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                                     @x3)
                                    (FStar.List.Tot.Base.length
                                     uu___511
                                     x_94fd74ae116a0cb948d5f982b8e6b851_5
                                     @x5)))
                                  ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                  (or
                                   label_5
                                   ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                   (=
                                    (FStar.List.Tot.Base.length
                                     uu___512
                                     x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                                     @x3)
                                    (FStar.List.Tot.Base.length
                                     uu___510
                                     x_dee1fce55d98a941bb0866fd9c109a94_6
                                     @x7)))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(54,47-54,51)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x9
                                       (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7))
                                      ;; def=Prims.fst(578,20-578,22); use=FStar.List.Pure.Base.fst(52,2-54,65)
                                      (=
                                       (FStar.List.Pure.Base.map3
                                        uu___512
                                        uu___511
                                        uu___510
                                        uu___509
                                        x_2e9af67cd8d6fe735e4c5b9bc5d3e59a_4
                                        x_94fd74ae116a0cb948d5f982b8e6b851_5
                                        x_dee1fce55d98a941bb0866fd9c109a94_6
                                        x_e3b9a19714f23ffb6b8593ffca33be5c_7
                                        x_936d540981d0ecc2408d5ded9de4f7c6_8
                                        @x3
                                        @x5
                                        @x7)
                                       @x9))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (HasType
                                         @x10
                                         (Prims.list uu___509 x_e3b9a19714f23ffb6b8593ffca33be5c_7))
                                        ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
                                        (Valid
                                         ;; def=Prims.fst(419,90-419,102); use=FStar.List.Pure.Base.fst(52,2-54,65)
                                         (ApplyTT @x1 @x10)))
                                       :qid @query.14)))
                                    :qid @query.13))))
                                :qid @query.12))))
                            :qid @query.11)))
                         :qid @query.10)))
                      :qid @query.9)))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Base.map3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.List.Pure.Base.map2
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Fuel-instrumented function name
(declare-fun
 FStar.List.Pure.Base.map2.fuel_instrumented
 (Fuel Universe Universe Universe Term Term Term Term Term Term)
 Term)
; _: a1 -> _: a2 -> b
(declare-fun
 Tm_arrow_012470824ab19129aecd2cb1216596d1
 (Term Term Term Universe Universe Universe)
 Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (FStar.List.Pure.Base.map2.fuel_instrumented MaxFuel @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :pattern ((FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid @fuel_correspondence_FStar.List.Pure.Base.map2.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Pure.Base.map2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (FStar.List.Pure.Base.map2.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (FStar.List.Pure.Base.map2.fuel_instrumented ZFuel @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :pattern
     ((FStar.List.Pure.Base.map2.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid @fuel_irrelevance_FStar.List.Pure.Base.map2.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Pure.Base.map2.fuel_instrumented))
; interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_012470824ab19129aecd2cb1216596d1))
; Equation for fuel-instrumented recursive function: FStar.List.Pure.Base.map2
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_type @u3))
      (HasType @x7 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x4 @x5 @x6 @u1 @u2 @u3))
      (HasType @x8 (Prims.list @u1 @x4))
      (HasType @x9 (Prims.list @u2 @x5))
      ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(32,8-32,12)
      (= (FStar.List.Tot.Base.length @u1 @x4 @x8) (FStar.List.Tot.Base.length @u2 @x5 @x9)))
     (=
      (FStar.List.Pure.Base.map2.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (let
        ((@lb10
          (FStar.Pervasives.Native.Mktuple2
           @u1
           @u2
           (Prims.list @u1 @x4)
           (Prims.list @u2 @x5)
           @x8
           @x9)))
       (ite
        (and
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb10))
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_2 @lb10)))
        (Prims.Nil @u3 @x6)
        (ite
         (and
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb10))
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb10)))
         (Prims.Cons
          @u3
          @x6
          (ApplyTT
           (ApplyTT @x7 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb10)))
           (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb10)))
          (FStar.List.Pure.Base.map2.fuel_instrumented
           @u0
           @u1
           @u2
           @u3
           @x4
           @x5
           @x6
           @x7
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb10))
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb10))))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.List.Pure.Base.map2.fuel_instrumented (SFuel @u0) @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_with_fuel_FStar.List.Pure.Base.map2.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Pure.Base.map2.fuel_instrumented))
; kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,14-32,23); use=FStar.List.Pure.Base.fst(32,14-32,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u5 @u3) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u5 @u3) @u4))))
    :qid kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1))
  :named kinding_Tm_arrow_012470824ab19129aecd2cb1216596d1))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_type @u3))
      (HasType @x7 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x4 @x5 @x6 @u1 @u2 @u3))
      (HasType @x8 (Prims.list @u1 @x4))
      (HasType @x9 (Prims.list @u2 @x5))
      ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(32,8-32,12)
      (= (FStar.List.Tot.Base.length @u1 @x4 @x8) (FStar.List.Tot.Base.length @u2 @x5 @x9)))
     (HasType
      (FStar.List.Pure.Base.map2.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u3 @x6)))
    :pattern ((FStar.List.Pure.Base.map2.fuel_instrumented @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid token_correspondence_FStar.List.Pure.Base.map2.fuel_instrumented))
  :named token_correspondence_FStar.List.Pure.Base.map2.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Pure.Base.map2; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(32,8-32,12); use=FStar.List.Pure.Base.fst(32,8-32,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(32,8-32,12)
      (= (FStar.List.Tot.Base.length @u0 @x3 @x7) (FStar.List.Tot.Base.length @u1 @x4 @x8))
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_arrow_012470824ab19129aecd2cb1216596d1 @x3 @x4 @x5 @u0 @u1 @u2))
      (HasType @x7 (Prims.list @u0 @x3))
      (HasType @x8 (Prims.list @u1 @x4)))
     (HasType
      (FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u2 @x5)))
    :pattern ((FStar.List.Pure.Base.map2 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.List.Pure.Base.map2))
  :named typing_FStar.List.Pure.Base.map2))
(push) ;; push{1
; universe local constant
(declare-fun uu___52 () Universe)
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x: a1 -> y: a2 -> a1 & a2
(declare-fun Tm_arrow_a1b6e1f817321649ec171b540bc83e41 (Term Term Universe Universe) Term)
; kinding_Tm_arrow_a1b6e1f817321649ec171b540bc83e41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(62,9-62,15); use=FStar.List.Pure.Base.fst(62,9-62,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3)))
    :pattern
     ((HasType (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x0 @x1 @u2 @u3) (Tm_type (U_max @u2 @u3))))
    :qid kinding_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
  :named kinding_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(62,9-62,15); use=FStar.List.Pure.Base.fst(62,9-62,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x2 @x3 @u4 @u5)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
; interpretation_Tm_arrow_a1b6e1f817321649ec171b540bc83e41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(62,9-62,15); use=FStar.List.Pure.Base.fst(62,9-62,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Pure.Base.fst(62,9-62,15); use=FStar.List.Pure.Base.fst(62,9-62,42)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.Pervasives.Native.tuple2 @u3 @u4 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_a1b6e1f817321649ec171b540bc83e41.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(62,9-62,15); use=FStar.List.Pure.Base.fst(62,9-62,42)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_a1b6e1f817321649ec171b540bc83e41.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_a1b6e1f817321649ec171b540bc83e41))
(declare-fun Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 (Term Term Universe Universe) Term)
; typing_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(62,41-62,42); use=FStar.List.Pure.Base.fst(62,41-62,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 @x0 @x1 @u2 @u3)
     (Tm_arrow_a1b6e1f817321649ec171b540bc83e41 @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 @x0 @x1 @u2 @u3))
    :qid typing_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858))
  :named typing_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858))
; interpretation_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(62,41-62,42); use=FStar.List.Pure.Base.fst(62,41-62,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 @x2 @x3 @u4 @u5) @x0) @x1)
     (FStar.Pervasives.Native.Mktuple2 @u4 @u5 @x2 @x3 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 @x2 @x3 @u4 @u5) @x0) @x1))
    :qid interpretation_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858))
  :named interpretation_Tm_abs_7ec80fc5e0d24853c098a474d4e8b858))
; Encoding query formula : forall (a1: Type) (a2: Type) (l1: Prims.list a1) (l2: Prims.list a2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (Prims.list (a1 & a2))).
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;     (forall (pure_result: Prims.list (a1 & a2)). p pure_result) ==>
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;     (forall (pure_result: Prims.list (a1 & a2)).
;         pure_result == FStar.List.Pure.Base.map2 (fun x y -> x, y) l1 l2 ==>
;         (forall (return_val: Prims.list (a1 & a2)). return_val == pure_result ==> p return_val))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let zip’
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
       (HasType @x0 (Tm_type uu___52))
       (HasType @x1 (Tm_type uu___53))
       (HasType @x2 (Prims.list uu___52 @x0))
       (HasType @x3 (Prims.list uu___53 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post
            (U_max uu___52 uu___53)
            (Prims.list
             (U_max uu___52 uu___53)
             (FStar.Pervasives.Native.tuple2 uu___52 uu___53 @x0 @x1))))
          ;; def=FStar.List.Pure.Base.fst(60,36-60,50); use=FStar.List.Pure.Base.fst(62,24-62,52)
          (=
           (FStar.List.Tot.Base.length uu___52 @x0 @x2)
           (FStar.List.Tot.Base.length uu___53 @x1 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(62,24-62,52)
          (forall ((@x5 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x5
               (Prims.list
                (U_max uu___52 uu___53)
                (FStar.Pervasives.Native.tuple2 uu___52 uu___53 @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(62,24-62,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(62,24-62,52)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(62,24-62,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(62,24-62,52)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Base.fst(62,24-62,52)
         (and
          ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(62,24-62,28)
          (or
           label_2
           ;; def=FStar.List.Pure.Base.fst(29,14-29,38); use=FStar.List.Pure.Base.fst(62,24-62,28)
           (=
            (FStar.List.Tot.Base.length uu___52 @x0 @x2)
            (FStar.List.Tot.Base.length uu___53 @x1 @x3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(62,24-62,52)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType
               @x5
               (Prims.list
                (U_max uu___52 uu___53)
                (FStar.Pervasives.Native.tuple2 uu___52 uu___53 @x0 @x1)))
              ;; def=FStar.List.Pure.Base.fst(28,9-62,52); use=FStar.List.Pure.Base.fst(62,24-62,52)
              (=
               @x5
               (FStar.List.Pure.Base.map2
                uu___52
                uu___53
                (U_max uu___52 uu___53)
                @x0
                @x1
                (FStar.Pervasives.Native.tuple2 uu___52 uu___53 @x0 @x1)
                (Tm_abs_7ec80fc5e0d24853c098a474d4e8b858 @x0 @x1 uu___52 uu___53)
                @x2
                @x3)))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType
                  @x6
                  (Prims.list
                   (U_max uu___52 uu___53)
                   (FStar.Pervasives.Native.tuple2 uu___52 uu___53 @x0 @x1)))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x6 @x5))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x4 @x6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Base.zip, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.List.Pure.Base.map3
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; Fuel-instrumented function name
(declare-fun
 FStar.List.Pure.Base.map3.fuel_instrumented
 (Fuel Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; _: a1 -> _: a2 -> _: a3 -> b
(declare-fun
 Tm_arrow_8f249154208eb63d20e7f6017168920f
 (Term Term Term Term Universe Universe Universe Universe)
 Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (=
     (FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
     (FStar.List.Pure.Base.map3.fuel_instrumented
      MaxFuel
      @u0
      @u1
      @u2
      @u3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11))
    :pattern ((FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid @fuel_correspondence_FStar.List.Pure.Base.map3.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Pure.Base.map3.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.List.Pure.Base.map3.fuel_instrumented
      (SFuel @u0)
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.List.Pure.Base.map3.fuel_instrumented
      ZFuel
      @u1
      @u2
      @u3
      @u4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12))
    :pattern
     ((FStar.List.Pure.Base.map3.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @fuel_irrelevance_FStar.List.Pure.Base.map3.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Pure.Base.map3.fuel_instrumented))
; interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8))
     (and
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2) (HasType @x11 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11) @x4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.2))
      ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x1 @x2 @x3 @x4 @u5 @u6 @u7 @u8)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_8f249154208eb63d20e7f6017168920f))
; Equation for fuel-instrumented recursive function: FStar.List.Pure.Base.map3
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (Tm_type @u4))
      (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4))
      (HasType @x10 (Prims.list @u1 @x5))
      (HasType @x11 (Prims.list @u2 @x6))
      (HasType @x12 (Prims.list @u3 @x7))
      ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u2 @x6 @x11))
      ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u3 @x7 @x12)))
     (=
      (FStar.List.Pure.Base.map3.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      (let
        ((@lb13
          (FStar.Pervasives.Native.Mktuple3
           @u1
           @u2
           @u3
           (Prims.list @u1 @x5)
           (Prims.list @u2 @x6)
           (Prims.list @u3 @x7)
           @x10
           @x11
           @x12)))
       (ite
        (and
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_1 @lb13))
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_2 @lb13))
         (is-Prims.Nil (FStar.Pervasives.Native.Mktuple3_@_3 @lb13)))
        (Prims.Nil @u4 @x8)
        (ite
         (and
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_1 @lb13))
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_2 @lb13))
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple3_@_3 @lb13)))
         (Prims.Cons
          @u4
          @x8
          (ApplyTT
           (ApplyTT
            (ApplyTT @x9 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_1 @lb13)))
            (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_2 @lb13)))
           (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple3_@_3 @lb13)))
          (FStar.List.Pure.Base.map3.fuel_instrumented
           @u0
           @u1
           @u2
           @u3
           @u4
           @x5
           @x6
           @x7
           @x8
           @x9
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_1 @lb13))
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_2 @lb13))
           (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple3_@_3 @lb13))))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.List.Pure.Base.map3.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid equation_with_fuel_FStar.List.Pure.Base.map3.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Pure.Base.map3.fuel_instrumented))
; kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,14-51,27); use=FStar.List.Pure.Base.fst(51,14-51,27)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_8f249154208eb63d20e7f6017168920f @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
     (Tm_type (U_max (U_max (U_max @u7 @u4) @u5) @u6)))
    :pattern
     ((HasType
       (Tm_arrow_8f249154208eb63d20e7f6017168920f @x0 @x1 @x2 @x3 @u4 @u5 @u6 @u7)
       (Tm_type (U_max (U_max (U_max @u7 @u4) @u5) @u6))))
    :qid kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f))
  :named kinding_Tm_arrow_8f249154208eb63d20e7f6017168920f))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (Tm_type @u4))
      (HasType @x9 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x5 @x6 @x7 @x8 @u1 @u2 @u3 @u4))
      (HasType @x10 (Prims.list @u1 @x5))
      (HasType @x11 (Prims.list @u2 @x6))
      (HasType @x12 (Prims.list @u3 @x7))
      ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u2 @x6 @x11))
      ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u1 @x5 @x10) (FStar.List.Tot.Base.length @u3 @x7 @x12)))
     (HasType
      (FStar.List.Pure.Base.map3.fuel_instrumented
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u4 @x8)))
    :pattern
     ((FStar.List.Pure.Base.map3.fuel_instrumented
       @u0
       @u1
       @u2
       @u3
       @u4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid token_correspondence_FStar.List.Pure.Base.map3.fuel_instrumented))
  :named token_correspondence_FStar.List.Pure.Base.map3.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Pure.Base.map3; Namespace FStar.List.Pure.Base
(assert
 (! ;; def=FStar.List.Pure.Base.fst(51,8-51,12); use=FStar.List.Pure.Base.fst(51,8-51,12)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (and
      ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u0 @x4 @x9) (FStar.List.Tot.Base.length @u1 @x5 @x10))
      ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(51,8-51,12)
      (= (FStar.List.Tot.Base.length @u0 @x4 @x9) (FStar.List.Tot.Base.length @u2 @x6 @x11))
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (Tm_arrow_8f249154208eb63d20e7f6017168920f @x4 @x5 @x6 @x7 @u0 @u1 @u2 @u3))
      (HasType @x9 (Prims.list @u0 @x4))
      (HasType @x10 (Prims.list @u1 @x5))
      (HasType @x11 (Prims.list @u2 @x6)))
     (HasType
      (FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
      (Tm_refine_e6a20897af47cb4788e2c962b52b1dc6 @u3 @x7)))
    :pattern ((FStar.List.Pure.Base.map3 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
    :qid typing_FStar.List.Pure.Base.map3))
  :named typing_FStar.List.Pure.Base.map3))
(push) ;; push{1
; universe local constant
(declare-fun uu___76 () Universe)
; universe local constant
(declare-fun uu___77 () Universe)
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x: a1 -> y: a2 -> z: a3 -> a1 & a2 & a3
(declare-fun
 Tm_arrow_181c09ed076b755c8747519bb77aefac
 (Term Term Term Universe Universe Universe)
 Term)
; kinding_Tm_arrow_181c09ed076b755c8747519bb77aefac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_181c09ed076b755c8747519bb77aefac @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_type (U_max (U_max @u3 @u5) @u4)))
    :pattern
     ((HasType
       (Tm_arrow_181c09ed076b755c8747519bb77aefac @x0 @x1 @x2 @u3 @u4 @u5)
       (Tm_type (U_max (U_max @u3 @u5) @u4))))
    :qid kinding_Tm_arrow_181c09ed076b755c8747519bb77aefac))
  :named kinding_Tm_arrow_181c09ed076b755c8747519bb77aefac))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_181c09ed076b755c8747519bb77aefac @x2 @x3 @x4 @u5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_181c09ed076b755c8747519bb77aefac @x2 @x3 @x4 @u5 @u6 @u7)))
    :qid FStar.List.Pure.Base_pre_typing_Tm_arrow_181c09ed076b755c8747519bb77aefac))
  :named FStar.List.Pure.Base_pre_typing_Tm_arrow_181c09ed076b755c8747519bb77aefac))
; interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_181c09ed076b755c8747519bb77aefac @x1 @x2 @x3 @u4 @u5 @u6))
     (and
      ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2) (HasType @x9 @x3))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)
          (FStar.Pervasives.Native.tuple3 @u4 @u5 @u6 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac.2))
      ;; def=FStar.List.Pure.Base.fst(70,10-70,20); use=FStar.List.Pure.Base.fst(70,10-70,52)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.List.Pure.Base_interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_181c09ed076b755c8747519bb77aefac @x1 @x2 @x3 @u4 @u5 @u6)))
    :qid FStar.List.Pure.Base_interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac))
  :named FStar.List.Pure.Base_interpretation_Tm_arrow_181c09ed076b755c8747519bb77aefac))
(declare-fun
 Tm_abs_00693277d19f23e6701beb6fa268c629
 (Term Term Term Universe Universe Universe)
 Term)
; typing_Tm_abs_00693277d19f23e6701beb6fa268c629
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(70,51-70,52); use=FStar.List.Pure.Base.fst(70,51-70,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_abs_00693277d19f23e6701beb6fa268c629 @x0 @x1 @x2 @u3 @u4 @u5)
     (Tm_arrow_181c09ed076b755c8747519bb77aefac @x0 @x1 @x2 @u3 @u4 @u5))
    :pattern ((Tm_abs_00693277d19f23e6701beb6fa268c629 @x0 @x1 @x2 @u3 @u4 @u5))
    :qid typing_Tm_abs_00693277d19f23e6701beb6fa268c629))
  :named typing_Tm_abs_00693277d19f23e6701beb6fa268c629))
; interpretation_Tm_abs_00693277d19f23e6701beb6fa268c629
;;; Fact-ids: 
(assert
 (! ;; def=FStar.List.Pure.Base.fst(70,51-70,52); use=FStar.List.Pure.Base.fst(70,51-70,52)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@u8 Universe))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_00693277d19f23e6701beb6fa268c629 @x3 @x4 @x5 @u6 @u7 @u8) @x0) @x1)
      @x2)
     (FStar.Pervasives.Native.Mktuple3 @u6 @u7 @u8 @x3 @x4 @x5 @x0 @x1 @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_00693277d19f23e6701beb6fa268c629 @x3 @x4 @x5 @u6 @u7 @u8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_00693277d19f23e6701beb6fa268c629))
  :named interpretation_Tm_abs_00693277d19f23e6701beb6fa268c629))
; Encoding query formula : forall (a1: Type) (a2: Type) (a3: Type) (l1: Prims.list a1) (l2: Prims.list a2) (l3: Prims.list a3).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (Prims.list (a1 & a2 & a3))).
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l3 /\
;     (forall (pure_result: Prims.list (a1 & a2 & a3)). p pure_result) ==>
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l2 /\
;     FStar.List.Tot.Base.length l1 == FStar.List.Tot.Base.length l3 /\
;     (forall (pure_result: Prims.list (a1 & a2 & a3)).
;         pure_result == FStar.List.Pure.Base.map3 (fun x y z -> x, y, z) l1 l2 l3 ==>
;         (forall (return_val: Prims.list (a1 & a2 & a3)). return_val == pure_result ==> p return_val)
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let zip3’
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
       (HasType @x0 (Tm_type uu___76))
       (HasType @x1 (Tm_type uu___77))
       (HasType @x2 (Tm_type uu___78))
       (HasType @x3 (Prims.list uu___76 @x0))
       (HasType @x4 (Prims.list uu___77 @x1))
       (HasType @x5 (Prims.list uu___78 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Prims.pure_post
            (U_max (U_max uu___76 uu___78) uu___77)
            (Prims.list
             (U_max (U_max uu___76 uu___78) uu___77)
             (FStar.Pervasives.Native.tuple3 uu___76 uu___77 uu___78 @x0 @x1 @x2))))
          ;; def=FStar.List.Pure.Base.fst(68,36-68,50); use=FStar.List.Pure.Base.fst(70,32-70,66)
          (=
           (FStar.List.Tot.Base.length uu___76 @x0 @x3)
           (FStar.List.Tot.Base.length uu___77 @x1 @x4))
          ;; def=FStar.List.Pure.Base.fst(68,54-68,68); use=FStar.List.Pure.Base.fst(70,32-70,66)
          (=
           (FStar.List.Tot.Base.length uu___76 @x0 @x3)
           (FStar.List.Tot.Base.length uu___78 @x2 @x5))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(70,32-70,66)
          (forall ((@x7 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x7
               (Prims.list
                (U_max (U_max uu___76 uu___78) uu___77)
                (FStar.Pervasives.Native.tuple3 uu___76 uu___77 uu___78 @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(70,32-70,66)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(70,32-70,66)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(70,32-70,66)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.List.Pure.Base.fst(70,32-70,66)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.List.Pure.Base.fst(70,32-70,66)
         (and
          ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(70,32-70,36)
          (or
           label_2
           ;; def=FStar.List.Pure.Base.fst(47,7-47,21); use=FStar.List.Pure.Base.fst(70,32-70,36)
           (=
            (FStar.List.Tot.Base.length uu___76 @x0 @x3)
            (FStar.List.Tot.Base.length uu___77 @x1 @x4)))
          ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(70,32-70,36)
          (or
           label_3
           ;; def=FStar.List.Pure.Base.fst(48,8-48,22); use=FStar.List.Pure.Base.fst(70,32-70,36)
           (=
            (FStar.List.Tot.Base.length uu___76 @x0 @x3)
            (FStar.List.Tot.Base.length uu___78 @x2 @x5)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.List.Pure.Base.fst(70,32-70,66)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType
               @x7
               (Prims.list
                (U_max (U_max uu___76 uu___78) uu___77)
                (FStar.Pervasives.Native.tuple3 uu___76 uu___77 uu___78 @x0 @x1 @x2)))
              ;; def=FStar.List.Pure.Base.fst(45,9-70,66); use=FStar.List.Pure.Base.fst(70,32-70,66)
              (=
               @x7
               (FStar.List.Pure.Base.map3
                uu___76
                uu___77
                uu___78
                (U_max (U_max uu___76 uu___78) uu___77)
                @x0
                @x1
                @x2
                (FStar.Pervasives.Native.tuple3 uu___76 uu___77 uu___78 @x0 @x1 @x2)
                (Tm_abs_00693277d19f23e6701beb6fa268c629 @x0 @x1 @x2 uu___76 uu___77 uu___78)
                @x3
                @x4
                @x5)))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x8
                  (Prims.list
                   (U_max (U_max uu___76 uu___78) uu___77)
                   (FStar.Pervasives.Native.tuple3 uu___76 uu___77 uu___78 @x0 @x1 @x2)))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x8 @x7))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x6 @x8)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.List.Pure.Base.zip3, 1)
; STATUS: unsat
