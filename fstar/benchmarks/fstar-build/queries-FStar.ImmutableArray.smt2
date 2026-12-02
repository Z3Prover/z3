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

(declare-fun FStar.ImmutableArray.Base.length (Universe Term Term) Term)
(declare-fun FStar.ImmutableArray.Base.t (Universe Term) Term)
(declare-fun FStar.ImmutableArray.to_list (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d21b073cd72c7bac404041ee214b3fa6 (Universe Term Term) Term)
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
; Constructor distinct
;;; Fact-ids: Name FStar.ImmutableArray.Base.t; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(42,4-42,5); use=FStar.ImmutableArray.Base.fsti(42,4-42,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.ImmutableArray.Base.t @u0 @x1)))
    :pattern ((FStar.ImmutableArray.Base.t @u0 @x1))
    :qid constructor_distinct_FStar.ImmutableArray.Base.t))
  :named constructor_distinct_FStar.ImmutableArray.Base.t))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; haseq for Tm_refine_d21b073cd72c7bac404041ee214b3fa6
;;; Fact-ids: Name FStar.ImmutableArray.Base.index; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(57,28-57,52); use=FStar.ImmutableArray.Base.fsti(57,28-57,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2))))
    :qid haseqTm_refine_d21b073cd72c7bac404041ee214b3fa6))
  :named haseqTm_refine_d21b073cd72c7bac404041ee214b3fa6))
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
; Lemma: FStar.ImmutableArray.Base.array_has_eq
;;; Fact-ids: Name FStar.ImmutableArray.Base.array_has_eq; Namespace FStar.ImmutableArray.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.ImmutableArray.Base.fsti(46,12-46,19); use=FStar.ImmutableArray.Base.fsti(46,12-46,19)
      (Valid
       ;; def=FStar.ImmutableArray.Base.fsti(46,12-46,19); use=FStar.ImmutableArray.Base.fsti(46,12-46,19)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.ImmutableArray.Base.fsti(47,11-47,22); use=FStar.ImmutableArray.Base.fsti(47,11-47,22)
     (Valid
      ;; def=FStar.ImmutableArray.Base.fsti(47,11-47,22); use=FStar.ImmutableArray.Base.fsti(47,11-47,22)
      (Prims.hasEq @u0 (FStar.ImmutableArray.Base.t @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.ImmutableArray.Base.t @u0 @x1)))
    :qid lemma_FStar.ImmutableArray.Base.array_has_eq))
  :named lemma_FStar.ImmutableArray.Base.array_has_eq))
; Lemma: FStar.ImmutableArray.length_spec
;;; Fact-ids: Name FStar.ImmutableArray.length_spec; Namespace FStar.ImmutableArray
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.ImmutableArray.Base.t @u0 @x1)))
     ;; def=FStar.ImmutableArray.fsti(56,10-56,57); use=FStar.ImmutableArray.fsti(56,10-56,57)
     (=
      (FStar.ImmutableArray.Base.length @u0 @x1 @x2)
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.ImmutableArray.to_list @u0 @x1 @x2))))
    :pattern ((FStar.ImmutableArray.Base.length @u0 @x1 @x2))
    :qid lemma_FStar.ImmutableArray.length_spec))
  :named lemma_FStar.ImmutableArray.length_spec))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
;;; Fact-ids: Name FStar.ImmutableArray.Base.index; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(57,28-57,52); use=FStar.ImmutableArray.Base.fsti(57,28-57,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.ImmutableArray.Base.fsti(57,37-57,49); use=FStar.ImmutableArray.Base.fsti(57,37-57,49)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.ImmutableArray.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d21b073cd72c7bac404041ee214b3fa6))
  :named refinement_interpretation_Tm_refine_d21b073cd72c7bac404041ee214b3fa6))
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
;;; Fact-ids: Name FStar.ImmutableArray.Base.index; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(57,28-57,52); use=FStar.ImmutableArray.Base.fsti(57,28-57,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d21b073cd72c7bac404041ee214b3fa6))
  :named refinement_kinding_Tm_refine_d21b073cd72c7bac404041ee214b3fa6))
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
;;; Fact-ids: Name FStar.ImmutableArray.Base.length; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(54,4-54,10); use=FStar.ImmutableArray.Base.fsti(54,4-54,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.ImmutableArray.Base.t @u0 @x1)))
     (HasType (FStar.ImmutableArray.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.ImmutableArray.Base.length @u0 @x1 @x2))
    :qid typing_FStar.ImmutableArray.Base.length))
  :named typing_FStar.ImmutableArray.Base.length))
; free var typing
;;; Fact-ids: Name FStar.ImmutableArray.Base.t; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(42,4-42,5); use=FStar.ImmutableArray.Base.fsti(42,4-42,5)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ImmutableArray.Base.t @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ImmutableArray.Base.t @u0 @x1))
    :qid typing_FStar.ImmutableArray.Base.t))
  :named typing_FStar.ImmutableArray.Base.t))
; free var typing
;;; Fact-ids: Name FStar.ImmutableArray.to_list; Namespace FStar.ImmutableArray
(assert
 (! ;; def=FStar.ImmutableArray.fsti(42,4-42,11); use=FStar.ImmutableArray.fsti(42,4-42,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.ImmutableArray.Base.t @u0 @x1)))
     (HasType (FStar.ImmutableArray.to_list @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.ImmutableArray.to_list @u0 @x1 @x2))
    :qid typing_FStar.ImmutableArray.to_list))
  :named typing_FStar.ImmutableArray.to_list))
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
(declare-fun a () Universe)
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
 (! ;; def=FStar.ImmutableArray.fsti(61,4-62,30); use=FStar.ImmutableArray.fsti(61,4-61,9)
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
;   (s: FStar.ImmutableArray.Base.t a)
;   (i: Prims.nat{i < FStar.ImmutableArray.Base.length s})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   i < FStar.ImmutableArray.Base.length s ==>
;   i < FStar.List.Tot.Base.length (FStar.ImmutableArray.to_list s)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.ImmutableArray.index_spec’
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
   ;; def=FStar.ImmutableArray.fsti(60,0-62,30); use=FStar.ImmutableArray.fsti(60,0-62,30)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ImmutableArray.Base.t a @x0))
       (HasType @x2 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 a @x0 @x1))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=FStar.ImmutableArray.fsti(60,45-60,57); use=FStar.ImmutableArray.fsti(61,57-61,58)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.ImmutableArray.Base.length a @x0 @x1))))
      ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(61,57-61,58)
      (or
       label_1
       ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(61,57-61,58)
       (<
        (BoxInt_proj_0 @x2)
        (BoxInt_proj_0 (FStar.List.Tot.Base.length a @x0 (FStar.ImmutableArray.to_list a @x0 @x1))))))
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

; QUERY ID: (FStar.ImmutableArray.index_spec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ImmutableArray.Base.of_list (Universe Term Term) Term)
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
; Lemma: FStar.ImmutableArray.to_list_of_list
;;; Fact-ids: Name FStar.ImmutableArray.to_list_of_list; Namespace FStar.ImmutableArray
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.ImmutableArray.fsti(47,10-47,36); use=FStar.ImmutableArray.fsti(47,10-47,36)
     (= (FStar.ImmutableArray.to_list @u0 @x1 (FStar.ImmutableArray.Base.of_list @u0 @x1 @x2)) @x2))
    :pattern ((FStar.ImmutableArray.Base.of_list @u0 @x1 @x2))
    :qid lemma_FStar.ImmutableArray.to_list_of_list))
  :named lemma_FStar.ImmutableArray.to_list_of_list))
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
;;; Fact-ids: Name FStar.ImmutableArray.Base.of_list; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(51,4-51,11); use=FStar.ImmutableArray.Base.fsti(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.ImmutableArray.Base.of_list @u0 @x1 @x2) (FStar.ImmutableArray.Base.t @u0 @x1)))
    :pattern ((FStar.ImmutableArray.Base.of_list @u0 @x1 @x2))
    :qid typing_FStar.ImmutableArray.Base.of_list))
  :named typing_FStar.ImmutableArray.Base.of_list))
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). l << FStar.ImmutableArray.Base.of_list l ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.ImmutableArray.to_list (FStar.ImmutableArray.Base.of_list l) <<
;         FStar.ImmutableArray.Base.of_list l ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let of_list_precedes’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (Prims.list a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(71,4-71,32)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.ImmutableArray.fsti(70,10-70,26); use=FStar.ImmutableArray.fsti(71,4-71,32)
              (or
               label_2
               ;; def=FStar.ImmutableArray.fsti(70,10-70,26); use=FStar.ImmutableArray.fsti(71,4-71,32)
               (Valid
                ;; def=FStar.ImmutableArray.fsti(70,10-70,26); use=FStar.ImmutableArray.fsti(71,4-71,32)
                (Prims.precedes
                 a
                 a
                 (Prims.list a @x0)
                 (FStar.ImmutableArray.Base.t a @x0)
                 @x1
                 (FStar.ImmutableArray.Base.of_list a @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(71,4-71,32)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.ImmutableArray.fsti(66,10-66,26); use=FStar.ImmutableArray.fsti(71,4-71,20)
             (Valid
              ;; def=FStar.ImmutableArray.fsti(66,10-66,26); use=FStar.ImmutableArray.fsti(71,4-71,20)
              (Prims.precedes
               a
               a
               (Prims.list a @x0)
               (FStar.ImmutableArray.Base.t a @x0)
               (FStar.ImmutableArray.to_list a @x0 (FStar.ImmutableArray.Base.of_list a @x0 @x1))
               (FStar.ImmutableArray.Base.of_list a @x0 @x1))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(71,4-71,32)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.ImmutableArray.of_list_precedes, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ImmutableArray.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.index (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.index.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
(declare-fun Tm_refine_f3a1334d3b10190c1395939660b6a4d8 (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.index @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.index.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.index @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.memP.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.memP
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_False
        (ite
         (is-Prims.Cons @lb5)
         (Prims.l_or
          (Prims.eq2 @u1 @x2 @x3 (Prims.Cons_@hd @lb5))
          (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Lemma: FStar.ImmutableArray.index_spec
;;; Fact-ids: Name FStar.ImmutableArray.index_spec; Namespace FStar.ImmutableArray
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ImmutableArray.Base.t @u0 @x1))
      (HasType @x3 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2)))
     ;; def=FStar.ImmutableArray.fsti(61,10-61,59); use=FStar.ImmutableArray.fsti(61,10-61,59)
     (=
      (FStar.ImmutableArray.Base.index @u0 @x1 @x2 @x3)
      (FStar.List.Tot.Base.index.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.ImmutableArray.to_list @u0 @x1 @x2)
       @x3)))
    :pattern ((FStar.ImmutableArray.Base.index @u0 @x1 @x2 @x3))
    :qid lemma_FStar.ImmutableArray.index_spec))
  :named lemma_FStar.ImmutableArray.index_spec))
; Lemma: FStar.List.Tot.Properties.lemma_index_memP
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(44,13-44,33); use=FStar.List.Tot.Properties.fsti(44,13-44,33)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(44,13-44,33); use=FStar.List.Tot.Properties.fsti(44,13-44,33)
      (FStar.List.Tot.Base.memP.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)
       @x2)))
    :pattern
     ((FStar.List.Tot.Base.memP.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)
       @x2))
    :qid lemma_FStar.List.Tot.Properties.lemma_index_memP))
  :named lemma_FStar.List.Tot.Properties.lemma_index_memP))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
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
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.ImmutableArray.Base.index; Namespace FStar.ImmutableArray.Base
(assert
 (! ;; def=FStar.ImmutableArray.Base.fsti(57,4-57,9); use=FStar.ImmutableArray.Base.fsti(57,4-57,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ImmutableArray.Base.t @u0 @x1))
      (HasType @x3 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 @u0 @x1 @x2)))
     (HasType (FStar.ImmutableArray.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.ImmutableArray.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.ImmutableArray.Base.index))
  :named typing_FStar.ImmutableArray.Base.index))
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
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2)))
     (HasType (FStar.List.Tot.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.List.Tot.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.index))
  :named typing_FStar.List.Tot.Base.index))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.memP))
  :named typing_FStar.List.Tot.Base.memP))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Type)
;   (s: FStar.ImmutableArray.Base.t a)
;   (i: Prims.nat{i < FStar.ImmutableArray.Base.length s}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.ImmutableArray.Base.index s i << s ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.ImmutableArray.to_list s << s ==>
;         (forall (b: Prims.list a).
;             FStar.ImmutableArray.to_list s == b ==>
;             (i < FStar.ImmutableArray.Base.length s ==> i < FStar.List.Tot.Base.length b) /\
;             (forall (any_result: i: Prims.nat{i < FStar.ImmutableArray.Base.length s}).
;                 i == any_result ==>
;                 (forall (any_result: a).
;                     FStar.List.Tot.Base.index b i == any_result ==>
;                     (forall (any_result: Prims.prop).
;                         FStar.List.Tot.Base.memP (FStar.List.Tot.Base.index b i) b == any_result ==>
;                         FStar.List.Tot.Base.memP (FStar.List.Tot.Base.index b i) b /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.List.Tot.Base.memP (FStar.List.Tot.Base.index b i) b ==>
;                             (i < FStar.ImmutableArray.Base.length s ==>
;                               i < FStar.List.Tot.Base.length b) /\
;                             (forall (any_result:
;                                 i: Prims.nat{i < FStar.ImmutableArray.Base.length s}).
;                                 i == any_result ==>
;                                 (forall (any_result: a).
;                                     FStar.List.Tot.Base.index b i == any_result ==>
;                                     (forall (pure_result: Prims.unit).
;                                         (FStar.List.Tot.Base.memP (FStar.List.Tot.Base.index b i) b ==>
;                                           FStar.List.Tot.Base.index b i << b) ==>
;                                         p pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elem_precedes’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.ImmutableArray.Base.t a @x0))
       (HasType @x2 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 a @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(76,4-81,5)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.ImmutableArray.fsti(75,10-75,26); use=FStar.ImmutableArray.fsti(76,4-81,5)
              (or
               label_2
               ;; def=FStar.ImmutableArray.fsti(75,10-75,26); use=FStar.ImmutableArray.fsti(76,4-81,5)
               (Valid
                ;; def=FStar.ImmutableArray.fsti(75,10-75,26); use=FStar.ImmutableArray.fsti(76,4-81,5)
                (Prims.precedes
                 a
                 a
                 @x0
                 (FStar.ImmutableArray.Base.t a @x0)
                 (FStar.ImmutableArray.Base.index a @x0 @x1 @x2)
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(76,4-81,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(76,4-81,5)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(76,4-81,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(76,4-81,5)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(77,6-77,22)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.ImmutableArray.fsti(66,10-66,26); use=FStar.ImmutableArray.fsti(77,6-77,22)
             (Valid
              ;; def=FStar.ImmutableArray.fsti(66,10-66,26); use=FStar.ImmutableArray.fsti(77,6-77,22)
              (Prims.precedes
               a
               a
               (Prims.list a @x0)
               (FStar.ImmutableArray.Base.t a @x0)
               (FStar.ImmutableArray.to_list a @x0 @x1)
               @x1)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.ImmutableArray.fsti(76,4-81,5)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.list a @x0))
                ;; def=FStar.ImmutableArray.fsti(78,10-78,23); use=FStar.ImmutableArray.fsti(78,10-78,23)
                (= (FStar.ImmutableArray.to_list a @x0 @x1) @x5))
               ;; def=Prims.fst(427,77-427,89); use=FStar.ImmutableArray.fsti(76,4-81,5)
               (and
                (implies
                 ;; def=FStar.ImmutableArray.fsti(74,49-74,61); use=FStar.ImmutableArray.fsti(79,28-79,29)
                 (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.ImmutableArray.Base.length a @x0 @x1)))
                 ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(79,28-79,29)
                 (or
                  label_3
                  ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(79,28-79,29)
                  (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (FStar.List.Tot.Base.length a @x0 @x5)))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.ImmutableArray.fsti(76,4-81,5)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 a @x0 @x1))
                    ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.ImmutableArray.fsti(76,4-81,5)
                    (= @x2 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.ImmutableArray.fsti(76,4-81,5)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 @x0)
                       ;; def=FStar.List.Tot.Base.fst(228,25-228,26); use=FStar.ImmutableArray.fsti(76,4-81,5)
                       (= (FStar.List.Tot.Base.index a @x0 @x5 @x2) @x7))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ImmutableArray.fsti(76,4-81,5)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.prop)
                          ;; def=Prims.fst(620,13-620,14); use=FStar.ImmutableArray.fsti(76,4-81,5)
                          (=
                           (FStar.List.Tot.Base.memP
                            a
                            @x0
                            (FStar.List.Tot.Base.index a @x0 @x5 @x2)
                            @x5)
                           @x8))
                         ;; def=Prims.fst(409,29-409,97); use=FStar.ImmutableArray.fsti(79,6-79,12)
                         (and
                          ;; def=FStar.ImmutableArray.fsti(79,13-79,33); use=FStar.ImmutableArray.fsti(79,6-79,12)
                          (or
                           label_4
                           ;; def=FStar.ImmutableArray.fsti(79,13-79,33); use=FStar.ImmutableArray.fsti(79,6-79,12)
                           (Valid
                            ;; def=FStar.ImmutableArray.fsti(79,13-79,33); use=FStar.ImmutableArray.fsti(79,6-79,12)
                            (FStar.List.Tot.Base.memP
                             a
                             @x0
                             (FStar.List.Tot.Base.index a @x0 @x5 @x2)
                             @x5)))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(79,6-79,12)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.unit)
                              ;; def=FStar.ImmutableArray.fsti(79,13-79,33); use=FStar.ImmutableArray.fsti(79,6-79,12)
                              (Valid
                               ;; def=FStar.ImmutableArray.fsti(79,13-79,33); use=FStar.ImmutableArray.fsti(79,6-79,12)
                               (FStar.List.Tot.Base.memP
                                a
                                @x0
                                (FStar.List.Tot.Base.index a @x0 @x5 @x2)
                                @x5)))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.ImmutableArray.fsti(76,4-81,5)
                             (and
                              (implies
                               ;; def=FStar.ImmutableArray.fsti(74,49-74,61); use=FStar.ImmutableArray.fsti(80,29-80,30)
                               (<
                                (BoxInt_proj_0 @x2)
                                (BoxInt_proj_0 (FStar.ImmutableArray.Base.length a @x0 @x1)))
                               ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(80,29-80,30)
                               (or
                                label_5
                                ;; def=FStar.List.Tot.Base.fst(89,40-89,52); use=FStar.ImmutableArray.fsti(80,29-80,30)
                                (<
                                 (BoxInt_proj_0 @x2)
                                 (BoxInt_proj_0 (FStar.List.Tot.Base.length a @x0 @x5)))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.ImmutableArray.fsti(76,4-81,5)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x10
                                   (Tm_refine_d21b073cd72c7bac404041ee214b3fa6 a @x0 @x1))
                                  ;; def=FStar.List.Tot.Base.fst(89,34-89,35); use=FStar.ImmutableArray.fsti(76,4-81,5)
                                  (= @x2 @x10))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.ImmutableArray.fsti(76,4-81,5)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 @x0)
                                     ;; def=FStar.List.Tot.Properties.fsti(766,3-766,4); use=FStar.ImmutableArray.fsti(76,4-81,5)
                                     (= (FStar.List.Tot.Base.index a @x0 @x5 @x2) @x11))
                                    ;; def=Prims.fst(409,36-409,97); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.unit)
                                        ;; def=FStar.List.Tot.Properties.fsti(770,11-770,32); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                        (implies
                                         ;; def=FStar.List.Tot.Properties.fsti(770,12-770,20); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                         (Valid
                                          ;; def=FStar.List.Tot.Properties.fsti(770,12-770,20); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                          (FStar.List.Tot.Base.memP
                                           a
                                           @x0
                                           (FStar.List.Tot.Base.index a @x0 @x5 @x2)
                                           @x5))
                                         ;; def=FStar.List.Tot.Properties.fsti(770,25-770,31); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                         (Valid
                                          ;; def=FStar.List.Tot.Properties.fsti(770,25-770,31); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                          (Prims.precedes
                                           a
                                           a
                                           @x0
                                           (Prims.list a @x0)
                                           (FStar.List.Tot.Base.index a @x0 @x5 @x2)
                                           @x5))))
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                       (Valid
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.ImmutableArray.fsti(80,6-80,19)
                                        (ApplyTT @x3 @x12)))
                                      :qid @query.11)))
                                   :qid @query.10)))
                                :qid @query.9))))
                            :qid @query.8))))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ImmutableArray.elem_precedes, 1)
; STATUS: unsat
