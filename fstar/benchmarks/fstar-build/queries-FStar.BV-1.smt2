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
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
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
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.BV.fsti(94,22-94,56)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(94,22-94,56)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,22-94,56)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(94,22-94,56)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))

(declare-fun Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fsti(94,22-94,56)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fsti(94,22-94,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.bool))
      ;; def=FStar.BV.fsti(94,37-94,54); use=FStar.BV.fsti(94,37-94,54)
      (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2)))
    :qid refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; haseq for Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fsti(94,22-94,56)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))))
    :qid haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (l: Prims.list Prims.bool).
;       (FStar.List.Tot.Base.length l >= 0 ==>
;         FStar.List.Tot.Base.length l >= 0 \/ FStar.List.Tot.Base.length l > 0) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;           return_val == FStar.List.Tot.Base.length l ==> n > 0 ==> n >= 0 \/ n > 0)) /\
; (forall (n: Prims.pos) (l: Prims.list Prims.bool {FStar.List.Tot.Base.length l = n}).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.list2bv’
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
   ;; def=FStar.BV.fsti(94,0-94,71); use=FStar.BV.fsti(94,0-94,71)
   (and
    ;; def=FStar.BV.fsti(94,0-94,71); use=FStar.BV.fsti(94,0-94,71)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(94,17-94,71); use=FStar.BV.fsti(94,17-94,71)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Prims.list U_zero Prims.bool))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(94,22-94,56)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,37-94,50)
            (>=
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(94,37-94,50)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,37-94,50)
             (>=
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(94,37-94,50)
             (>
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(94,22-94,56)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
               ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(94,22-94,56)
               (= @x2 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(94,53-94,54)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(94,53-94,54)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,53-94,54)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(94,53-94,54)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.BV.fsti(94,0-94,71); use=FStar.BV.fsti(94,0-94,71)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(94,69-94,70)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,69-94,70)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(94,69-94,70)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.3))))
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

; QUERY ID: (FStar.BV.list2bv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.op_At_Bar (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.seq_of_list (Universe Term Term) Term)
(declare-fun Tm_refine_b21f98b6ca50013c6e539e770c013c08 (Universe Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for FStar.Seq.Base.op_At_Bar
;;; Fact-ids: Name FStar.Seq.Base.op_At_Bar; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(62,4-62,13); use=FStar.Seq.Base.fsti(62,4-62,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3) (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.op_At_Bar))
  :named equation_FStar.Seq.Base.op_At_Bar))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.BV.fst(56,4-56,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(56,4-56,11)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,4-56,11)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,4-56,11)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
(declare-fun Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.bool))
      ;; def=FStar.BV.fsti(94,37-94,54); use=FStar.BV.fst(56,4-56,11)
      (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2)))
    :qid refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; haseq for Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))))
    :qid haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; Encoding query formula : forall (n: Prims.pos) (l: Prims.list Prims.bool {FStar.List.Tot.Base.length l = n}).
;   (* - Could not prove post-condition *)
;   FStar.List.Tot.Base.length l == FStar.Seq.Base.length (FStar.Seq.Base.seq_of_list l) ==>
;   FStar.Seq.Base.length (FStar.Seq.Base.seq_of_list l) = n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let list2bv’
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
       (HasType @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))
       ;; def=FStar.Seq.Base.fsti(30,52-30,77); use=FStar.BV.fst(56,19-56,34)
       (=
        (FStar.List.Tot.Base.length U_zero Prims.bool @x1)
        (FStar.Seq.Base.length U_zero Prims.bool (FStar.Seq.Base.seq_of_list U_zero Prims.bool @x1))))
      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BV.fst(56,19-56,34)
      (or
       label_1
       ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BV.fst(56,19-56,34)
       (=
        (FStar.Seq.Base.length U_zero Prims.bool (FStar.Seq.Base.seq_of_list U_zero Prims.bool @x1))
        @x0)))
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

; QUERY ID: (FStar.BV.list2bv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.BV.fst(56,19-56,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(56,19-56,34)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,19-56,34)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,19-56,34)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l: Prims.list Prims.bool).
;     (FStar.List.Tot.Base.length l >= 0 ==>
;       FStar.List.Tot.Base.length l >= 0 \/ FStar.List.Tot.Base.length l > 0) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;         return_val == FStar.List.Tot.Base.length l ==> n > 0 ==> n >= 0 \/ n > 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let list2bv’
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
      ;; def=FStar.BV.fst(56,19-56,34); use=FStar.BV.fst(56,19-56,34)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero Prims.bool))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(56,19-56,34)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,19-56,34)
           (>=
            (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(56,4-56,11)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,19-56,34)
            (>=
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,19-56,34)
            (>
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(56,19-56,34)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(56,19-56,34)
              (= @x2 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,19-56,34)
              (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(56,13-56,14)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,19-56,34)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,19-56,34)
              (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.list2bv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv_t (Term) Term)
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; Equation for FStar.BV.bv_t
;;; Fact-ids: Name FStar.BV.bv_t; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(22,4-22,8); use=FStar.BV.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (= (FStar.BV.bv_t @x0) (FStar.BitVector.bv_t @x0))
    :pattern ((FStar.BV.bv_t @x0))
    :qid equation_FStar.BV.bv_t))
  :named equation_FStar.BV.bv_t))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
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
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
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
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.BV.fst(56,4-56,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(56,4-56,11)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(56,4-56,11)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(56,4-56,11)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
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
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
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
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (_: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (l: Prims.list Prims.bool).
;       (FStar.List.Tot.Base.length l >= 0 ==>
;         FStar.List.Tot.Base.length l >= 0 \/ FStar.List.Tot.Base.length l > 0) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;           return_val == FStar.List.Tot.Base.length l ==> n > 0 ==> n >= 0 \/ n > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bv2list’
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
   ;; def=FStar.BV.fsti(97,0-97,72); use=FStar.BV.fsti(97,0-97,72)
   (and
    ;; def=FStar.BV.fsti(97,0-97,72); use=FStar.BV.fsti(97,0-97,72)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(97,29-97,30)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(97,29-97,30)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(97,29-97,30)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(97,0-97,72); use=FStar.BV.fsti(97,0-97,72)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
       ;; def=FStar.BV.fsti(97,17-97,72); use=FStar.BV.fsti(97,17-97,72)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Prims.list U_zero Prims.bool))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(97,38-97,72)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(97,53-97,66)
            (>=
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x2))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(97,53-97,66)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(97,53-97,66)
             (>=
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x2))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(97,53-97,66)
             (>
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x2))
              (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(97,38-97,72)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
               ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(97,38-97,72)
               (= @x3 (FStar.List.Tot.Base.length U_zero Prims.bool @x2))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(97,69-97,70)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(97,69-97,70)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(97,69-97,70)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(97,69-97,70)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.3))))
         :qid @query.2)))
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

; QUERY ID: (FStar.BV.bv2list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.seq_to_list (Universe Term Term) Term)
(declare-fun Tm_refine_97286b406018c8659cdb053df840f284 (Universe Term Term) Term)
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
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (s: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *)
;   FStar.List.Tot.Base.length (FStar.Seq.Base.seq_to_list s) == FStar.Seq.Base.length s ==>
;   FStar.List.Tot.Base.length (FStar.Seq.Base.seq_to_list s) = n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv2list’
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
       (HasType @x1 (FStar.BV.bv_t @x0))
       ;; def=FStar.Seq.Base.fsti(28,52-28,77); use=FStar.BV.fst(57,19-57,34)
       (=
        (FStar.List.Tot.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.seq_to_list U_zero Prims.bool @x1))
        (FStar.Seq.Base.length U_zero Prims.bool @x1)))
      ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fst(57,19-57,34)
      (or
       label_1
       ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fst(57,19-57,34)
       (=
        (FStar.List.Tot.Base.length
         U_zero
         Prims.bool
         (FStar.Seq.Base.seq_to_list U_zero Prims.bool @x1))
        @x0)))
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

; QUERY ID: (FStar.BV.bv2list, 2)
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
; While typechecking the top-level declaration ‘let bv2list’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(57,19-57,34)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(57,13-57,14)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(57,19-57,34)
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

; QUERY ID: (FStar.BV.bv2list, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv2list (Term Term) Term)
(declare-fun FStar.BV.list2bv (Term Term) Term)
(declare-fun Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 (Term) Term)
; Equation for FStar.BV.bv2list
;;; Fact-ids: Name FStar.BV.bv2list; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(57,4-57,11); use=FStar.BV.fst(57,4-57,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.bv2list @x0 @x1) (FStar.Seq.Base.seq_to_list U_zero Prims.bool @x1))
    :pattern ((FStar.BV.bv2list @x0 @x1))
    :qid equation_FStar.BV.bv2list))
  :named equation_FStar.BV.bv2list))
; Equation for FStar.BV.list2bv
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(56,4-56,11); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.list2bv @x0 @x1) (FStar.Seq.Base.seq_of_list U_zero Prims.bool @x1))
    :pattern ((FStar.BV.list2bv @x0 @x1))
    :qid equation_FStar.BV.list2bv))
  :named equation_FStar.BV.list2bv))
; haseq for Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))))
    :qid haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named haseqTm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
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
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.bool))
      ;; def=FStar.BV.fsti(94,37-94,54); use=FStar.BV.fst(56,4-56,11)
      (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x2)))
    :qid refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_interpretation_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; refinement kinding
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fsti(94,22-94,56); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
  :named refinement_kinding_Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832))
; free var typing
;;; Fact-ids: Name FStar.BV.bv2list; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(57,4-57,11); use=FStar.BV.fst(57,4-57,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bv2list @x0 @x1) (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
    :pattern ((FStar.BV.bv2list @x0 @x1))
    :qid typing_FStar.BV.bv2list))
  :named typing_FStar.BV.bv2list))
; free var typing
;;; Fact-ids: Name FStar.BV.list2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(56,4-56,11); use=FStar.BV.fst(56,4-56,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
     (HasType (FStar.BV.list2bv @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.list2bv @x0 @x1))
    :qid typing_FStar.BV.list2bv))
  :named typing_FStar.BV.list2bv))
(push) ;; push{1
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
 (! ;; def=FStar.BV.fsti(100,22-100,28); use=FStar.BV.fsti(100,6-100,11)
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








(declare-fun Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fsti(100,39-100,67)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named refinement_kinding_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fsti(100,39-100,67)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.bool))
      ;; def=FStar.BV.fsti(97,53-99,58); use=FStar.BV.fsti(100,39-100,67)
      (or
       ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,40-100,47)
       (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2)
       ;; def=FStar.BV.fsti(99,41-99,58); use=FStar.BV.fsti(100,65-100,66)
       (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x2)))
    :qid refinement_interpretation_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named refinement_interpretation_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
; haseq for Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fsti(100,39-100,67)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0))))
    :qid haseqTm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named haseqTm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))






; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (a: Prims.list Prims.bool).
;       (FStar.List.Tot.Base.length a >= 0 ==>
;         FStar.List.Tot.Base.length a >= 0 \/ FStar.List.Tot.Base.length a > 0) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;           return_val == FStar.List.Tot.Base.length a ==> n > 0 ==> n >= 0 \/ n > 0)) /\
; (forall (n: Prims.pos)
;     (a: Prims.list Prims.bool {FStar.List.Tot.Base.length a = n})
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     Prims.hasEq (Prims.list Prims.bool) /\
;     (forall (l: Prims.list Prims.bool).
;         (FStar.List.Tot.Base.length l >= 0 ==>
;           FStar.List.Tot.Base.length l >= 0 \/ FStar.List.Tot.Base.length l > 0) /\
;         (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;             return_val == FStar.List.Tot.Base.length l ==> n > 0 ==> n >= 0 \/ n > 0) /\
;         (~(FStar.List.Tot.Base.length l = n) ==>
;           (FStar.List.Tot.Base.length l >= 0 ==>
;             FStar.List.Tot.Base.length l >= 0 \/ FStar.List.Tot.Base.length l > 0) /\
;           (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;               return_val == FStar.List.Tot.Base.length l ==> n > 0 ==> n >= 0 \/ n > 0))) /\
;     (forall (any_result: Type0).
;         l:
;         Prims.list Prims.bool {FStar.List.Tot.Base.length l = n \/ FStar.List.Tot.Base.length l = n} ==
;         any_result ==>
;         (FStar.List.Tot.Base.length (FStar.BV.bv2list (FStar.BV.list2bv a)) = n ==>
;           FStar.List.Tot.Base.length (FStar.BV.bv2list (FStar.BV.list2bv a)) = n \/
;           FStar.List.Tot.Base.length (FStar.BV.bv2list (FStar.BV.list2bv a)) = n) /\
;         (forall (return_val:
;             l:
;             Prims.list Prims.bool
;               {FStar.List.Tot.Base.length l = n \/ FStar.List.Tot.Base.length l = n}).
;             return_val == FStar.BV.bv2list (FStar.BV.list2bv a) ==>
;             FStar.List.Tot.Base.length a = n ==>
;             FStar.List.Tot.Base.length a = n \/ FStar.List.Tot.Base.length a = n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.list2bv_bij’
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
   ;; def=FStar.BV.fsti(99,0-100,68); use=FStar.BV.fsti(99,0-100,68)
   (and
    ;; def=FStar.BV.fsti(99,0-100,68); use=FStar.BV.fsti(99,0-100,68)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(99,21-100,68); use=FStar.BV.fsti(99,21-100,68)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (Prims.list U_zero Prims.bool))
          ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(99,26-99,60)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(99,41-99,54)
            (>=
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(99,41-99,54)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(99,41-99,54)
             (>=
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(99,41-99,54)
             (>
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(99,26-99,60)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
               ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(99,26-99,60)
               (= @x2 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(99,57-99,58)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(99,57-99,58)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(99,57-99,58)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(99,57-99,58)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.BV.fsti(99,0-100,68); use=FStar.BV.fsti(99,0-100,68)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(100,39-100,67)
       (and
        ;; def=FStar.BV.fsti(97,42-97,51); use=FStar.BV.fsti(100,40-100,47)
        (or
         label_3
         ;; def=FStar.BV.fsti(97,42-97,51); use=FStar.BV.fsti(100,40-100,47)
         (Valid
          ;; def=FStar.BV.fsti(97,42-97,51); use=FStar.BV.fsti(100,40-100,47)
          (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
        ;; def=FStar.BV.fsti(100,39-100,67); use=FStar.BV.fsti(100,39-100,67)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 (Prims.list U_zero Prims.bool))
           ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(100,39-100,67)
           (and
            (implies
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,40-100,47)
             (>=
              (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(100,40-100,47)
             (or
              label_4
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,40-100,47)
              (>=
               (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
               (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,40-100,47)
              (>
               (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
               (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(100,39-100,67)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(100,39-100,67)
                (= @x4 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,39-100,67)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(100,58-100,59)
               (or
                label_5
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,39-100,67)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,39-100,67)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.5))
            (implies
             ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,40-100,47)
             (not
              ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,40-100,47)
              (= (FStar.List.Tot.Base.length U_zero Prims.bool @x3) @x0))
             ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(100,39-100,67)
             (and
              (implies
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,39-100,67)
               (>=
                (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(100,65-100,66)
               (or
                label_6
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,39-100,67)
                (>=
                 (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,39-100,67)
                (>
                 (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
                 (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(100,39-100,67)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(100,39-100,67)
                  (= @x4 (FStar.List.Tot.Base.length U_zero Prims.bool @x3))
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,39-100,67)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fsti(99,57-99,58)
                 (or
                  label_7
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(100,39-100,67)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(100,39-100,67)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.6))))))
          :qid @query.4))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(100,39-100,67)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 (Tm_type U_zero))
            ;; def=Prims.fst(556,31-556,32); use=FStar.BV.fsti(100,39-100,67)
            (= (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0) @x3))
           ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(100,39-100,67)
           (and
            (implies
             ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,40-100,62)
             (=
              (FStar.List.Tot.Base.length
               U_zero
               Prims.bool
               (FStar.BV.bv2list @x0 (FStar.BV.list2bv @x0 @x1)))
              @x0)
             ;; def=FStar.BV.fsti(97,53-99,58); use=FStar.BV.fsti(100,40-100,62)
             (or
              label_8
              ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,40-100,47)
              (=
               (FStar.List.Tot.Base.length
                U_zero
                Prims.bool
                (FStar.BV.bv2list @x0 (FStar.BV.list2bv @x0 @x1)))
               @x0)
              ;; def=FStar.BV.fsti(99,41-99,58); use=FStar.BV.fsti(100,40-100,62)
              (=
               (FStar.List.Tot.Base.length
                U_zero
                Prims.bool
                (FStar.BV.bv2list @x0 (FStar.BV.list2bv @x0 @x1)))
               @x0)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(100,39-100,67)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0))
                ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(100,39-100,67)
                (= @x4 (FStar.BV.bv2list @x0 (FStar.BV.list2bv @x0 @x1)))
                ;; def=FStar.BV.fsti(99,41-99,58); use=FStar.BV.fsti(100,65-100,66)
                (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x0))
               ;; def=FStar.BV.fsti(97,53-99,58); use=FStar.BV.fsti(100,65-100,66)
               (or
                label_9
                ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fsti(100,65-100,66)
                (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x0)
                ;; def=FStar.BV.fsti(99,41-99,58); use=FStar.BV.fsti(100,65-100,66)
                (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x0)))
              :qid @query.8))))
          :qid @query.7))))
      :qid @query.3))))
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

; QUERY ID: (FStar.BV.list2bv_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fst(58,23-58,45)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named refinement_kinding_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fst(58,23-58,45)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.bool))
      ;; def=FStar.BV.fsti(97,53-99,58); use=FStar.BV.fst(58,23-58,45)
      (or
       ;; def=FStar.BV.fsti(97,53-97,70); use=FStar.BV.fst(58,23-58,45)
       (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2)
       ;; def=FStar.BV.fsti(99,41-99,58); use=FStar.BV.fst(58,23-58,45)
       (= (FStar.List.Tot.Base.length U_zero Prims.bool @x1) @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x2)))
    :qid refinement_interpretation_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named refinement_interpretation_Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
; haseq for Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(97,39-99,58); use=FStar.BV.fst(58,23-58,45)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_65c2104c5458aa256aa8f3bd6d9cecbc @x0))))
    :qid haseqTm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
  :named haseqTm_refine_65c2104c5458aa256aa8f3bd6d9cecbc))
; Encoding query formula : forall (n: Prims.pos) (a: Prims.list Prims.bool {FStar.List.Tot.Base.length a = n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.bv2list (FStar.BV.list2bv a) = a ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.seq_to_list (FStar.Seq.Base.seq_of_list a) == a ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let list2bv_bij’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_0ccf8fb438c084a2d5c3b42ec7fd4832 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(58,23-58,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BV.fsti(100,39-100,67); use=FStar.BV.fst(58,23-58,45)
              (or
               label_2
               ;; def=FStar.BV.fsti(100,39-100,67); use=FStar.BV.fst(58,23-58,45)
               (= (FStar.BV.bv2list @x0 (FStar.BV.list2bv @x0 @x1)) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(58,23-58,45)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Seq.Properties.fsti(442,12-442,46); use=FStar.BV.fst(58,25-58,43)
             (=
              (FStar.Seq.Base.seq_to_list
               U_zero
               Prims.bool
               (FStar.Seq.Base.seq_of_list U_zero Prims.bool @x1))
              @x1))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(58,23-58,45)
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

; QUERY ID: (FStar.BV.list2bv_bij, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (a: Prims.list Prims.bool).
;     (FStar.List.Tot.Base.length a >= 0 ==>
;       FStar.List.Tot.Base.length a >= 0 \/ FStar.List.Tot.Base.length a > 0) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;         return_val == FStar.List.Tot.Base.length a ==> n > 0 ==> n >= 0 \/ n > 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let list2bv_bij’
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
      ;; def=FStar.BV.fst(58,23-58,45); use=FStar.BV.fst(58,23-58,45)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Prims.list U_zero Prims.bool))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(58,23-58,45)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(58,23-58,45)
           (>=
            (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
            (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(58,4-58,15)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(58,23-58,45)
            (>=
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(58,23-58,45)
            (>
             (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
             (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(58,23-58,45)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(58,23-58,45)
              (= @x2 (FStar.List.Tot.Base.length U_zero Prims.bool @x1))
              ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(58,23-58,45)
              (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(642,18-645,23); use=FStar.BV.fst(58,17-58,18)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(58,23-58,45)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(58,23-58,45)
              (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.list2bv_bij, 3)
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
 (! ;; def=FStar.BV.fsti(103,22-103,28); use=FStar.BV.fsti(103,6-103,11)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bv2list_bij’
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
   ;; def=FStar.BV.fsti(102,0-103,68); use=FStar.BV.fsti(102,0-103,68)
   (and
    ;; def=FStar.BV.fsti(102,0-103,68); use=FStar.BV.fsti(102,0-103,68)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(102,35-102,36)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(102,35-102,36)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(102,35-102,36)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(102,0-103,68); use=FStar.BV.fsti(102,0-103,68)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(103,39-103,67)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(102,35-102,36)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(103,39-103,67)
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

; QUERY ID: (FStar.BV.bv2list_bij, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.list2bv (FStar.BV.bv2list a) = a ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.seq_of_list (FStar.Seq.Base.seq_to_list a) == a ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv2list_bij’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(59,23-59,45)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BV.fsti(103,39-103,67); use=FStar.BV.fst(59,23-59,45)
              (or
               label_2
               ;; def=FStar.BV.fsti(103,39-103,67); use=FStar.BV.fst(59,23-59,45)
               (= (FStar.BV.list2bv @x0 (FStar.BV.bv2list @x0 @x1)) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(59,23-59,45)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Seq.Properties.fsti(438,12-438,46); use=FStar.BV.fst(59,25-59,43)
             (=
              (FStar.Seq.Base.seq_of_list
               U_zero
               Prims.bool
               (FStar.Seq.Base.seq_to_list U_zero Prims.bool @x1))
              @x1))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(59,23-59,45)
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

; QUERY ID: (FStar.BV.bv2list_bij, 2)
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
; While typechecking the top-level declaration ‘let bv2list_bij’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(59,23-59,45)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(59,17-59,18)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(59,23-59,45)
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

; QUERY ID: (FStar.BV.bv2list_bij, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvand’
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
   ;; def=FStar.BV.fsti(108,0-108,48); use=FStar.BV.fsti(108,0-108,48)
   (and
    ;; def=FStar.BV.fsti(108,0-108,48); use=FStar.BV.fsti(108,0-108,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(108,0-108,48); use=FStar.BV.fsti(108,0-108,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(108,31-108,32)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,31-108,32)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,31-108,32)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(108,0-108,48); use=FStar.BV.fsti(108,0-108,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(108,31-108,32)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,31-108,32)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,31-108,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(108,0-108,48); use=FStar.BV.fsti(108,0-108,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(108,46-108,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,46-108,47)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(108,46-108,47)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvand (Term Term Term) Term)
(declare-fun FStar.BV.int2bv (Term Term) Term)
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logand_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logand_vec @x0 @x1 @x2)
     (FStar.BitVector.logand_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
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
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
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
; Equation for FStar.BV.bvand
;;; Fact-ids: Name FStar.BV.bvand; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(61,4-61,9); use=FStar.BV.fst(61,4-61,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvand @x0 @x1 @x2) (FStar.BitVector.logand_vec @x0 @x1 @x2))
    :pattern ((FStar.BV.bvand @x0 @x1 @x2))
    :qid equation_FStar.BV.bvand))
  :named equation_FStar.BV.bvand))
; Equation for FStar.BV.int2bv
;;; Fact-ids: Name FStar.BV.int2bv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(27,4-27,10); use=FStar.BV.fst(27,4-27,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.int2bv @x0 @x1) (FStar.UInt.to_vec @x0 @x1))
    :pattern ((FStar.BV.int2bv @x0 @x1))
    :qid equation_FStar.BV.int2bv))
  :named equation_FStar.BV.int2bv))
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
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logand_vec
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_AmpAmp
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_AmpAmp
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logand_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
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
; Lemma: FStar.BitVector.logand_vec_definition
;;; Fact-ids: Name FStar.BitVector.logand_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(52,21-52,75); use=FStar.BitVector.fsti(52,21-52,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_AmpAmp
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logand_vec_definition))
  :named lemma_FStar.BitVector.logand_vec_definition))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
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
;;; Fact-ids: Name FStar.BV.bvand; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(61,4-61,9); use=FStar.BV.fst(61,4-61,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvand @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvand @x0 @x1 @x2))
    :qid typing_FStar.BV.bvand))
  :named typing_FStar.BV.bvand))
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
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logand_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logand_vec))
  :named typing_FStar.BitVector.logand_vec))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fsti(115,11-115,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named refinement_kinding_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fsti(115,11-115,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fsti(115,11-115,54)
      (= (FStar.BV.bvand @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named refinement_interpretation_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
; haseq for Tm_refine_055c5d38ccf2156bb6d0b148b95714b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fsti(115,11-115,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named haseqTm_refine_055c5d38ccf2156bb6d0b148b95714b6))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(116,5-116,43); use=FStar.BV.fsti(116,5-116,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvand (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_logand’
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
   ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
   (and
    ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(112,15-112,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(112,15-112,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(112,15-112,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(113,15-113,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(113,15-113,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(113,15-113,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(114,13-114,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(114,13-114,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(114,13-114,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(115,19-115,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(115,19-115,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(115,19-115,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(110,0-116,43); use=FStar.BV.fsti(110,0-116,43)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(116,20-116,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(116,20-116,21)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(116,20-116,21)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_logand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bv2int (Term Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.logand (Term Term Term) Term)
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
; Equation for FStar.UInt.logand
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logand @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logand_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid equation_FStar.UInt.logand))
  :named equation_FStar.UInt.logand))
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
; Lemma: FStar.BV.inverse_num_lemma
;;; Fact-ids: Name FStar.BV.inverse_num_lemma; Namespace FStar.BV
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(33,4-33,21)
     (= @x1 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x1))))
    :pattern ((FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x1)))
    :qid lemma_FStar.BV.inverse_num_lemma))
  :named lemma_FStar.BV.inverse_num_lemma))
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
; free var typing
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logand @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid typing_FStar.UInt.logand))
  :named typing_FStar.UInt.logand))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fst(62,4-62,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named refinement_kinding_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fst(62,4-62,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fst(62,4-62,17)
      (= (FStar.BV.bvand @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named refinement_interpretation_Tm_refine_055c5d38ccf2156bb6d0b148b95714b6))
; haseq for Tm_refine_055c5d38ccf2156bb6d0b148b95714b6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(115,11-115,54); use=FStar.BV.fst(62,4-62,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055c5d38ccf2156bb6d0b148b95714b6))
  :named haseqTm_refine_055c5d38ccf2156bb6d0b148b95714b6))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvand (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.logand x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvand (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvand (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_logand’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_055c5d38ccf2156bb6d0b148b95714b6 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(63,2-63,61)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(116,11-116,43); use=FStar.BV.fst(63,2-63,61)
              (or
               label_2
               ;; def=FStar.BV.fsti(116,11-116,43); use=FStar.BV.fst(63,2-63,61)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.logand @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(63,2-63,61)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(63,2-63,19)
             (=
              (FStar.BV.bvand @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvand @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(63,2-63,61)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_logand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_logand’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(63,2-63,61)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(62,19-62,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(63,2-63,61)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(63,2-63,61)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(62,19-62,20)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(63,2-63,61)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(63,2-63,61)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(62,19-62,20)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(63,2-63,61)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(63,2-63,61)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(62,19-62,20)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(63,2-63,61)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_logand, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvxor’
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
   ;; def=FStar.BV.fsti(119,0-119,48); use=FStar.BV.fsti(119,0-119,48)
   (and
    ;; def=FStar.BV.fsti(119,0-119,48); use=FStar.BV.fsti(119,0-119,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(119,0-119,48); use=FStar.BV.fsti(119,0-119,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(119,31-119,32)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,31-119,32)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,31-119,32)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(119,0-119,48); use=FStar.BV.fsti(119,0-119,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(119,31-119,32)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,31-119,32)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,31-119,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(119,0-119,48); use=FStar.BV.fsti(119,0-119,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(119,46-119,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,46-119,47)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(119,46-119,47)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvxor (Term Term Term) Term)
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logxor_vec @x0 @x1 @x2)
     (FStar.BitVector.logxor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
; Equation for FStar.BV.bvxor
;;; Fact-ids: Name FStar.BV.bvxor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(65,4-65,9); use=FStar.BV.fst(65,4-65,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvxor @x0 @x1 @x2) (FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :pattern ((FStar.BV.bvxor @x0 @x1 @x2))
    :qid equation_FStar.BV.bvxor))
  :named equation_FStar.BV.bvxor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logxor_vec
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_disEquality
          Prims.bool
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_disEquality
           Prims.bool
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logxor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logxor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logxor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(63,21-63,75); use=FStar.BitVector.fsti(63,21-63,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_disEquality
       Prims.bool
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logxor_vec_definition))
  :named lemma_FStar.BitVector.logxor_vec_definition))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BV.bvxor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(65,4-65,9); use=FStar.BV.fst(65,4-65,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvxor @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvxor @x0 @x1 @x2))
    :qid typing_FStar.BV.bvxor))
  :named typing_FStar.BV.bvxor))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logxor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logxor_vec))
  :named typing_FStar.BitVector.logxor_vec))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fsti(126,11-126,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named refinement_kinding_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fsti(126,11-126,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fsti(126,11-126,54)
      (= (FStar.BV.bvxor @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named refinement_interpretation_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
; haseq for Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fsti(126,11-126,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named haseqTm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(127,5-127,43); use=FStar.BV.fsti(127,5-127,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvxor (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_logxor’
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
   ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
   (and
    ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(123,15-123,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(123,15-123,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(123,15-123,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(124,15-124,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(124,15-124,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(124,15-124,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(125,13-125,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(125,13-125,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(125,13-125,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(126,19-126,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(126,19-126,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(126,19-126,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(121,0-127,43); use=FStar.BV.fsti(121,0-127,43)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(127,20-127,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(127,20-127,21)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(127,20-127,21)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_logxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.logxor (Term Term Term) Term)
; Equation for FStar.UInt.logxor
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logxor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logxor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logxor))
  :named equation_FStar.UInt.logxor))
; free var typing
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logxor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logxor))
  :named typing_FStar.UInt.logxor))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fst(66,4-66,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named refinement_kinding_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fst(66,4-66,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fst(66,4-66,17)
      (= (FStar.BV.bvxor @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named refinement_interpretation_Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
; haseq for Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(126,11-126,54); use=FStar.BV.fst(66,4-66,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
  :named haseqTm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvxor (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.logxor x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvxor (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvxor (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_logxor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_4dd8a4a5ddafdb3c9c796bfe4e5fb605 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(67,2-67,55)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(127,11-127,43); use=FStar.BV.fst(67,2-67,55)
              (or
               label_2
               ;; def=FStar.BV.fsti(127,11-127,43); use=FStar.BV.fst(67,2-67,55)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.logxor @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(67,2-67,55)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(67,2-67,19)
             (=
              (FStar.BV.bvxor @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvxor @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(67,2-67,55)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_logxor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_logxor’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(67,2-67,55)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(66,19-66,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(67,2-67,55)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(67,2-67,55)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(66,19-66,20)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(67,2-67,55)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(67,2-67,55)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(66,19-66,20)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(67,2-67,55)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(67,2-67,55)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(66,19-66,20)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(67,2-67,55)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_logxor, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvor’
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
   ;; def=FStar.BV.fsti(130,0-130,47); use=FStar.BV.fsti(130,0-130,47)
   (and
    ;; def=FStar.BV.fsti(130,0-130,47); use=FStar.BV.fsti(130,0-130,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(130,0-130,47); use=FStar.BV.fsti(130,0-130,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(130,30-130,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,30-130,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,30-130,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(130,0-130,47); use=FStar.BV.fsti(130,0-130,47)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(130,30-130,31)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,30-130,31)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,30-130,31)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(130,0-130,47); use=FStar.BV.fsti(130,0-130,47)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(130,45-130,46)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,45-130,46)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(130,45-130,46)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvor (Term Term Term) Term)
(declare-fun FStar.BitVector.logor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logor_vec @x0 @x1 @x2)
     (FStar.BitVector.logor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
; Equation for FStar.BV.bvor
;;; Fact-ids: Name FStar.BV.bvor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(69,4-69,8); use=FStar.BV.fst(69,4-69,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvor @x0 @x1 @x2) (FStar.BitVector.logor_vec @x0 @x1 @x2))
    :pattern ((FStar.BV.bvor @x0 @x1 @x2))
    :qid equation_FStar.BV.bvor))
  :named equation_FStar.BV.bvor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logor_vec
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_BarBar
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_BarBar
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(74,21-74,74); use=FStar.BitVector.fsti(74,21-74,74)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_BarBar
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logor_vec_definition))
  :named lemma_FStar.BitVector.logor_vec_definition))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BV.bvor; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(69,4-69,8); use=FStar.BV.fst(69,4-69,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvor @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvor @x0 @x1 @x2))
    :qid typing_FStar.BV.bvor))
  :named typing_FStar.BV.bvor))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logor_vec))
  :named typing_FStar.BitVector.logor_vec))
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
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_33f4d97b22d9c96c56c341b5674fee29 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fsti(137,11-137,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named refinement_kinding_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fsti(137,11-137,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fsti(137,11-137,53)
      (= (FStar.BV.bvor @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named refinement_interpretation_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
; haseq for Tm_refine_33f4d97b22d9c96c56c341b5674fee29
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fsti(137,11-137,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named haseqTm_refine_33f4d97b22d9c96c56c341b5674fee29))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(138,5-138,42); use=FStar.BV.fsti(138,5-138,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvor (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_logor’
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
   ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
   (and
    ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(134,15-134,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(134,15-134,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(134,15-134,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(135,15-135,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(135,15-135,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(135,15-135,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(136,13-136,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(136,13-136,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(136,13-136,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(137,18-137,19)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(137,18-137,19)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(137,18-137,19)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(132,0-138,42); use=FStar.BV.fsti(132,0-138,42)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(138,20-138,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(138,20-138,21)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(138,20-138,21)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_logor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.logor (Term Term Term) Term)
; Equation for FStar.UInt.logor
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logor))
  :named equation_FStar.UInt.logor))
; free var typing
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logor))
  :named typing_FStar.UInt.logor))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_33f4d97b22d9c96c56c341b5674fee29 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fst(70,4-70,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named refinement_kinding_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fst(70,4-70,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fst(70,4-70,16)
      (= (FStar.BV.bvor @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named refinement_interpretation_Tm_refine_33f4d97b22d9c96c56c341b5674fee29))
; haseq for Tm_refine_33f4d97b22d9c96c56c341b5674fee29
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(137,11-137,53); use=FStar.BV.fst(70,4-70,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_33f4d97b22d9c96c56c341b5674fee29))
  :named haseqTm_refine_33f4d97b22d9c96c56c341b5674fee29))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvor (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.int2bv (FStar.UInt.logor x y) == z ==> p pure_result
;     ) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvor (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvor (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_logor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_33f4d97b22d9c96c56c341b5674fee29 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(71,2-71,54)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(138,11-138,42); use=FStar.BV.fst(71,2-71,54)
              (or
               label_2
               ;; def=FStar.BV.fsti(138,11-138,42); use=FStar.BV.fst(71,2-71,54)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.logor @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(71,2-71,54)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(71,2-71,19)
             (=
              (FStar.BV.bvor @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvor @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(71,2-71,54)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_logor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_logor’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(71,2-71,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(70,18-70,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(71,2-71,54)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(71,2-71,54)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(70,18-70,19)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(71,2-71,54)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(71,2-71,54)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(70,18-70,19)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(71,2-71,54)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(71,2-71,54)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(70,18-70,19)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(71,2-71,54)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_logor, 3)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvnot’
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
   ;; def=FStar.BV.fsti(141,0-141,46); use=FStar.BV.fsti(141,0-141,46)
   (and
    ;; def=FStar.BV.fsti(141,0-141,46); use=FStar.BV.fsti(141,0-141,46)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(141,29-141,30)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(141,29-141,30)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(141,29-141,30)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(141,0-141,46); use=FStar.BV.fsti(141,0-141,46)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(141,44-141,45)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(141,44-141,45)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(141,44-141,45)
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

; QUERY ID: (FStar.BV.bvnot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvnot (Term Term) Term)
(declare-fun FStar.BitVector.lognot_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.lognot_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BitVector.lognot_vec @x0 @x1)
     (FStar.BitVector.lognot_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
; Equation for FStar.BV.bvnot
;;; Fact-ids: Name FStar.BV.bvnot; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(73,4-73,9); use=FStar.BV.fst(73,4-73,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.BV.bvnot @x0 @x1) (FStar.BitVector.lognot_vec @x0 @x1))
    :pattern ((FStar.BV.bvnot @x0 @x1))
    :qid equation_FStar.BV.bvnot))
  :named equation_FStar.BV.bvnot))
; Equation for fuel-instrumented recursive function: FStar.BitVector.lognot_vec
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
         (FStar.BitVector.lognot_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
; Lemma: FStar.BitVector.lognot_vec_definition
;;; Fact-ids: Name FStar.BitVector.lognot_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(85,21-85,64); use=FStar.BitVector.fsti(85,21-85,64)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2)
      (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2))
    :qid lemma_FStar.BitVector.lognot_vec_definition))
  :named lemma_FStar.BitVector.lognot_vec_definition))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BV.bvnot; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(73,4-73,9); use=FStar.BV.fst(73,4-73,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvnot @x0 @x1) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvnot @x0 @x1))
    :qid typing_FStar.BV.bvnot))
  :named typing_FStar.BV.bvnot))
; free var typing
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.lognot_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid typing_FStar.BitVector.lognot_vec))
  :named typing_FStar.BitVector.lognot_vec))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_723657712cbe235209903dc796491764 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fsti(143,67-143,96)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_723657712cbe235209903dc796491764))
  :named refinement_kinding_Tm_refine_723657712cbe235209903dc796491764))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fsti(143,67-143,96)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_723657712cbe235209903dc796491764 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fsti(143,67-143,96)
      (= (FStar.BV.bvnot @x2 (FStar.BV.int2bv @x2 @x3)) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_723657712cbe235209903dc796491764 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_723657712cbe235209903dc796491764))
  :named refinement_interpretation_Tm_refine_723657712cbe235209903dc796491764))
; haseq for Tm_refine_723657712cbe235209903dc796491764
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fsti(143,67-143,96)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2))))
    :qid haseqTm_refine_723657712cbe235209903dc796491764))
  :named haseqTm_refine_723657712cbe235209903dc796491764))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(144,5-144,41); use=FStar.BV.fsti(144,5-144,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (z: FStar.BV.bv_t n).
;             (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;             n > 0 ==> n >= 0))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvnot (FStar.BV.int2bv x) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_lognot’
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
   ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
   (and
    ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(143,41-143,42)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,41-143,42)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,41-143,42)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(143,55-143,56)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,55-143,56)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,55-143,56)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.BV.bv_t @x0))
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(143,75-143,76)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,75-143,76)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(143,75-143,76)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(143,0-144,41); use=FStar.BV.fsti(143,0-144,41)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType @x3 (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(144,20-144,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(144,20-144,21)
       (or
        label_4
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(144,20-144,21)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_lognot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lognot (Term Term) Term)
; Equation for FStar.UInt.lognot
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.lognot @x0 @x1)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.lognot_vec @x0 (FStar.UInt.to_vec @x0 @x1))))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid equation_FStar.UInt.lognot))
  :named equation_FStar.UInt.lognot))
; free var typing
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lognot @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid typing_FStar.UInt.lognot))
  :named typing_FStar.UInt.lognot))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_723657712cbe235209903dc796491764 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fst(74,4-74,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_723657712cbe235209903dc796491764))
  :named refinement_kinding_Tm_refine_723657712cbe235209903dc796491764))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fst(74,4-74,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_723657712cbe235209903dc796491764 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fst(74,4-74,17)
      (= (FStar.BV.bvnot @x2 (FStar.BV.int2bv @x2 @x3)) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_723657712cbe235209903dc796491764 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_723657712cbe235209903dc796491764))
  :named refinement_interpretation_Tm_refine_723657712cbe235209903dc796491764))
; haseq for Tm_refine_723657712cbe235209903dc796491764
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(143,67-143,96); use=FStar.BV.fst(74,4-74,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2))))
    :qid haseqTm_refine_723657712cbe235209903dc796491764))
  :named haseqTm_refine_723657712cbe235209903dc796491764))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvnot (FStar.BV.int2bv x) == y)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.int2bv (FStar.UInt.lognot x) == y ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvnot (FStar.BV.int2bv x) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvnot (FStar.BV.int2bv x))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_lognot’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType @x3 (Tm_refine_723657712cbe235209903dc796491764 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(75,2-75,44)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.BV.fsti(144,11-144,41); use=FStar.BV.fst(75,2-75,44)
              (or
               label_2
               ;; def=FStar.BV.fsti(144,11-144,41); use=FStar.BV.fst(75,2-75,44)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.lognot @x0 @x1)) @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(75,2-75,44)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(75,2-75,19)
             (=
              (FStar.BV.bvnot @x0 (FStar.BV.int2bv @x0 @x1))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int @x0 (FStar.BV.bvnot @x0 (FStar.BV.int2bv @x0 @x1))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(75,2-75,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.BV.int2bv_lognot, 2)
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
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.BV.bv_t n).
;           (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;           n > 0 ==> n >= 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_lognot’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(75,2-75,44)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(74,19-74,20)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(75,2-75,44)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(75,2-75,44)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(74,19-74,20)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(75,2-75,44)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (FStar.BV.bv_t @x0))
               ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(75,2-75,44)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(74,19-74,20)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(75,2-75,44)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_lognot, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvshl'’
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
   ;; def=FStar.BV.fsti(151,0-151,59); use=FStar.BV.fsti(151,0-151,59)
   (and
    ;; def=FStar.BV.fsti(151,0-151,59); use=FStar.BV.fsti(151,0-151,59)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(151,0-151,59); use=FStar.BV.fsti(151,0-151,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(151,30-151,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,30-151,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,30-151,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(151,0-151,59); use=FStar.BV.fsti(151,0-151,59)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(151,42-151,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,42-151,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,42-151,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(151,0-151,59); use=FStar.BV.fsti(151,0-151,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(151,57-151,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,57-151,58)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(151,57-151,58)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvshl', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;   (n > 0 ==> n >= 0) /\ (FStar.UInt.size (FStar.BV.bv2int s) n ==> FStar.BV.bv2int s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvshl'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=FStar.BV.fst(78,13-79,37); use=FStar.BV.fst(78,51-79,37)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(79,2-79,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(78,51-78,52)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(79,2-79,37)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(79,24-79,37)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(79,24-79,37)
         (FStar.UInt.size (FStar.BV.bv2int @x0 @x2) @x0))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(79,24-79,37)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(79,24-79,37)
         (>= (BoxInt_proj_0 (FStar.BV.bv2int @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))))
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

; QUERY ID: (FStar.BV.bvshl', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvshl'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(79,2-79,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(78,30-78,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(79,2-79,37)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(79,2-79,37)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(78,42-78,43)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(79,2-79,37)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvshl', 3)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvshl’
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
   ;; def=FStar.BV.fsti(155,0-155,59); use=FStar.BV.fsti(155,0-155,59)
   (and
    ;; def=FStar.BV.fsti(155,0-155,59); use=FStar.BV.fsti(155,0-155,59)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(155,30-155,31)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(155,30-155,31)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(155,30-155,31)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(155,0-155,59); use=FStar.BV.fsti(155,0-155,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Prims.nat)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(155,57-155,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(155,57-155,58)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(155,57-155,58)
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

; QUERY ID: (FStar.BV.bvshl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvshl’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 Prims.nat)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(81,2-81,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(80,47-80,48)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(81,2-81,31)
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

; QUERY ID: (FStar.BV.bvshl, 2)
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
; While typechecking the top-level declaration ‘let bvshl’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(81,2-81,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(80,29-80,30)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(81,2-81,31)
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

; QUERY ID: (FStar.BV.bvshl, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshl_ (Term Term Term) Term)
(declare-fun FStar.BitVector.shift_left_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Tm_refine_6ccf0869e6825997ab860bb25791c11f (Term Term) Term)
(declare-fun Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 (Term Term) Term)
; Equation for FStar.BV.bvshl'
;;; Fact-ids: Name FStar.BV.bvshl'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(78,4-78,10); use=FStar.BV.fst(78,4-78,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvshl_ @x0 @x1 @x2)
     (FStar.BitVector.shift_left_vec @x0 @x1 (FStar.BV.bv2int @x0 @x2)))
    :pattern ((FStar.BV.bvshl_ @x0 @x1 @x2))
    :qid equation_FStar.BV.bvshl_))
  :named equation_FStar.BV.bvshl_))
; Equation for FStar.BitVector.shift_left_vec
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_left_vec @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x2 @x0)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BitVector.zero_vec @x0)
       (let ((@lb4 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
        (ite
         (= @lb4 (BoxBool true))
         @x1
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 @x2 @x0)
          (FStar.BitVector.zero_vec @x2)))))))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_left_vec))
  :named equation_FStar.BitVector.shift_left_vec))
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
; haseq for Tm_refine_6ccf0869e6825997ab860bb25791c11f
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1))))
    :qid haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
; haseq for Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1))))
    :qid haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; Lemma: FStar.BitVector.shift_left_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x2)))
     ;; def=FStar.BitVector.fsti(137,21-137,60); use=FStar.BitVector.fsti(137,21-137,60)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_1))
; Lemma: FStar.BitVector.shift_left_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(142,21-142,70); use=FStar.BitVector.fsti(142,21-142,70)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Addition @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_2))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; free var typing
;;; Fact-ids: Name FStar.BV.bvshl'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(78,4-78,10); use=FStar.BV.fst(78,4-78,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvshl_ @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshl_ @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshl_))
  :named typing_FStar.BV.bvshl_))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_left_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_left_vec))
  :named typing_FStar.BitVector.shift_left_vec))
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
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0656ce1a3955275afb84acad9ebc87c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fsti(162,11-162,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named refinement_kinding_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fsti(162,11-162,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fsti(162,11-162,55)
      (= (FStar.BV.bvshl_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named refinement_interpretation_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
; haseq for Tm_refine_0656ce1a3955275afb84acad9ebc87c8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fsti(162,11-162,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named haseqTm_refine_0656ce1a3955275afb84acad9ebc87c8))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(163,5-163,47); use=FStar.BV.fsti(163,5-163,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvshl' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_shl'’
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
   ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
   (and
    ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(159,15-159,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(159,15-159,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(159,15-159,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(160,15-160,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(160,15-160,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(160,15-160,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(161,13-161,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(161,13-161,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(161,13-161,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(162,20-162,21)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(162,20-162,21)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(162,20-162,21)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(157,0-163,47); use=FStar.BV.fsti(157,0-163,47)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(163,11-163,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(163,20-163,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(163,20-163,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(163,20-163,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(163,11-163,47)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-158,6); use=FStar.BV.fsti(163,11-163,47)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(163,11-163,47)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(163,12-163,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(163,11-163,47)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(163,11-163,47)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(163,11-163,47)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(163,39-163,40)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(163,39-163,40)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(163,39-163,40)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(163,39-163,40)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_shl', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.shift_left (Term Term Term) Term)
; Equation for FStar.UInt.shift_left
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_left @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_left_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_left))
  :named equation_FStar.UInt.shift_left))
; Lemma: FStar.UInt.shift_left_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_left_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(553,17-553,58); use=FStar.UInt.fsti(553,17-553,58)
     (=
      (FStar.UInt.shift_left @x0 @x1 @x2)
      (Prims.op_Modulus
       (Prims.op_Star @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))
       (Prims.pow2.fuel_instrumented ZFuel @x0))))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_left_value_lemma))
  :named lemma_FStar.UInt.shift_left_value_lemma))
; free var typing
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_left @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_left))
  :named typing_FStar.UInt.shift_left))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0656ce1a3955275afb84acad9ebc87c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fst(83,4-83,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named refinement_kinding_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fst(83,4-83,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fst(83,4-83,15)
      (= (FStar.BV.bvshl_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named refinement_interpretation_Tm_refine_0656ce1a3955275afb84acad9ebc87c8))
; haseq for Tm_refine_0656ce1a3955275afb84acad9ebc87c8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(162,11-162,55); use=FStar.BV.fst(83,4-83,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0656ce1a3955275afb84acad9ebc87c8))
  :named haseqTm_refine_0656ce1a3955275afb84acad9ebc87c8))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvshl' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.shift_left x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvshl' (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvshl' (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_shl'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0656ce1a3955275afb84acad9ebc87c8 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(84,2-84,62)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(163,11-163,47); use=FStar.BV.fst(84,2-84,62)
              (or
               label_2
               ;; def=FStar.BV.fsti(163,11-163,47); use=FStar.BV.fst(84,2-84,62)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.shift_left @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(84,2-84,62)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(84,2-84,19)
             (=
              (FStar.BV.bvshl_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvshl_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(84,2-84,62)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_shl', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_shl'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(84,2-84,62)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(83,17-83,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(84,2-84,62)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(84,2-84,62)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(83,17-83,18)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(84,2-84,62)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(84,2-84,62)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(83,17-83,18)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(84,2-84,62)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(84,2-84,62)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(83,17-83,18)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(84,2-84,62)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_shl', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshl (Term Term Term) Term)
(declare-fun FStar.BV.int2bv_nat (Term Term) Term)
; Equation for FStar.BV.bvshl
;;; Fact-ids: Name FStar.BV.bvshl; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(80,4-80,9); use=FStar.BV.fst(80,4-80,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvshl @x0 @x1 @x2) (FStar.BV.bvshl_ @x0 @x1 (FStar.BV.int2bv_nat @x0 @x2)))
    :pattern ((FStar.BV.bvshl @x0 @x1 @x2))
    :qid equation_FStar.BV.bvshl))
  :named equation_FStar.BV.bvshl))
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
; free var typing
;;; Fact-ids: Name FStar.BV.bvshl; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(80,4-80,9); use=FStar.BV.fst(80,4-80,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvshl @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshl @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshl))
  :named typing_FStar.BV.bvshl))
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
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ddeb23c9db1458a5100f74220b44d060 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fsti(170,11-170,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named refinement_kinding_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fsti(170,11-170,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fsti(170,11-170,42)
      (= (FStar.BV.bvshl @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named refinement_interpretation_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
; haseq for Tm_refine_ddeb23c9db1458a5100f74220b44d060
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fsti(170,11-170,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named haseqTm_refine_ddeb23c9db1458a5100f74220b44d060))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(171,5-171,47); use=FStar.BV.fsti(171,5-171,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Prims.eqtype).
;                         FStar.BV.bv_t n == any_result ==>
;                         (forall (return_val: Prims.eqtype).
;                             return_val == FStar.BV.bv_t n ==>
;                             FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvshl (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_shl’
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
   ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
   (and
    ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(167,15-167,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(167,15-167,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(167,15-167,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(168,15-168,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(168,15-168,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(168,15-168,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(169,13-169,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(169,13-169,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(169,13-169,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(166,8-171,47)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(170,19-170,20)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(170,19-170,20)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(170,19-170,20)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(166,8-171,47)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.pos)
                        ;; def=FStar.BV.fsti(46,10-166,6); use=FStar.BV.fsti(166,8-171,47)
                        (= @x0 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(166,8-171,47)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.eqtype)
                           ;; def=FStar.BV.fsti(46,20-155,59); use=FStar.BV.fsti(170,12-170,17)
                           (= (FStar.BV.bv_t @x0) @x5))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(166,8-171,47)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.eqtype)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(166,8-171,47)
                              (= @x6 (FStar.BV.bv_t @x0))
                              ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(166,8-171,47)
                              (= (FStar.BV.bv_t @x0) @x6)
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(170,35-170,36)
                              (Valid
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(170,35-170,36)
                               (FStar.UInt.size @x2 @x0)))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(170,35-170,36)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(170,35-170,36)
                              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                            :qid @query.6)))
                         :qid @query.5)))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(165,0-171,47); use=FStar.BV.fsti(165,0-171,47)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(171,11-171,47)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(171,20-171,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(171,20-171,21)
         (or
          label_6
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(171,20-171,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(171,11-171,47)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-166,6); use=FStar.BV.fsti(171,11-171,47)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(171,11-171,47)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(171,12-171,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(171,11-171,47)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(171,11-171,47)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(171,11-171,47)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(171,39-171,40)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(171,39-171,40)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(171,39-171,40)
                 (or
                  label_7
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(171,39-171,40)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.10)))
             :qid @query.9)))
          :qid @query.8))))
      :qid @query.7))))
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

; QUERY ID: (FStar.BV.int2bv_shl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ddeb23c9db1458a5100f74220b44d060 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fst(85,4-85,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named refinement_kinding_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fst(85,4-85,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fst(85,4-85,14)
      (= (FStar.BV.bvshl @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named refinement_interpretation_Tm_refine_ddeb23c9db1458a5100f74220b44d060))
; haseq for Tm_refine_ddeb23c9db1458a5100f74220b44d060
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(170,11-170,42); use=FStar.BV.fst(85,4-85,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ddeb23c9db1458a5100f74220b44d060))
  :named haseqTm_refine_ddeb23c9db1458a5100f74220b44d060))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvshl (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.shift_left x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv_nat y == FStar.BV.int2bv y ==>
;         (FStar.UInt.size y n ==> y >= 0) /\
;         (forall (any_result: FStar.UInt.uint_t n).
;             y == any_result ==>
;             (forall (any_result: FStar.BV.bv_t n).
;                 FStar.BV.bvshl (FStar.BV.int2bv x) y == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.BV.bvshl (FStar.BV.int2bv x) y =
;                     FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvshl (FStar.BV.int2bv x) y)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_shl’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_ddeb23c9db1458a5100f74220b44d060 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(86,2-87,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(171,11-171,47); use=FStar.BV.fst(86,2-87,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(171,11-171,47); use=FStar.BV.fst(86,2-87,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.shift_left @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(86,2-87,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(86,2-87,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(86,2-87,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(86,2-87,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(86,2-86,18)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(86,2-86,18)
             (= (FStar.BV.int2bv_nat @x0 @x2) (FStar.BV.int2bv @x0 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(86,2-87,49)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(87,47-87,48)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(87,47-87,48)
               (FStar.UInt.size @x2 @x0))
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(87,47-87,48)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(87,47-87,48)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(86,2-87,49)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.BV.fsti(155,34-155,35); use=FStar.BV.fst(86,2-87,49)
                 (= @x2 @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(86,2-87,49)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.BV.bv_t @x0))
                    ;; def=FStar.BV.fsti(78,33-78,36); use=FStar.BV.fst(86,2-87,49)
                    (= (FStar.BV.bvshl @x0 (FStar.BV.int2bv @x0 @x1) @x2) @x8))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(87,2-87,19)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.unit)
                       ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(87,2-87,19)
                       (=
                        (FStar.BV.bvshl @x0 (FStar.BV.int2bv @x0 @x1) @x2)
                        (FStar.BV.int2bv
                         @x0
                         (FStar.BV.bv2int @x0 (FStar.BV.bvshl @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(87,2-87,19)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(87,2-87,19)
                       (ApplyTT @x5 @x9)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_shl, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: Prims.eqtype).
;                       FStar.BV.bv_t n == any_result ==>
;                       (forall (return_val: Prims.eqtype).
;                           return_val == FStar.BV.bv_t n ==>
;                           FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_shl’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(86,2-87,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(85,16-85,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(86,2-87,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(86,2-87,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(85,16-85,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(86,2-87,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(86,2-87,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(85,16-85,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(86,2-87,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(86,2-87,49)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(86,2-87,49)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(85,16-85,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(86,2-87,49)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(86,2-87,49)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.pos)
                       ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.BV.fst(86,2-87,49)
                       (= @x0 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(86,2-87,49)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.eqtype)
                          ;; def=FStar.BV.fsti(46,20-155,59); use=FStar.BV.fst(86,2-87,49)
                          (= (FStar.BV.bv_t @x0) @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(86,2-87,49)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(86,2-87,49)
                             (= @x6 (FStar.BV.bv_t @x0))
                             ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(86,2-87,49)
                             (= (FStar.BV.bv_t @x0) @x6)
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(86,2-87,49)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(86,2-87,49)
                              (FStar.UInt.size @x2 @x0)))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(85,22-85,23)
                            (or
                             label_5
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(86,2-87,49)
                             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.6)))
                        :qid @query.5)))
                     :qid @query.4))))
                 :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_shl, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvshr'’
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
   ;; def=FStar.BV.fsti(179,0-179,59); use=FStar.BV.fsti(179,0-179,59)
   (and
    ;; def=FStar.BV.fsti(179,0-179,59); use=FStar.BV.fsti(179,0-179,59)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(179,0-179,59); use=FStar.BV.fsti(179,0-179,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(179,30-179,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,30-179,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,30-179,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(179,0-179,59); use=FStar.BV.fsti(179,0-179,59)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(179,42-179,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,42-179,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,42-179,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(179,0-179,59); use=FStar.BV.fsti(179,0-179,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(179,57-179,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,57-179,58)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(179,57-179,58)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvshr', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;   (n > 0 ==> n >= 0) /\ (FStar.UInt.size (FStar.BV.bv2int s) n ==> FStar.BV.bv2int s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvshr'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=FStar.BV.fst(89,13-90,38); use=FStar.BV.fst(89,51-90,38)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(90,2-90,38)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(89,51-89,52)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(90,2-90,38)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(90,25-90,38)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(90,25-90,38)
         (FStar.UInt.size (FStar.BV.bv2int @x0 @x2) @x0))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(90,25-90,38)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(90,25-90,38)
         (>= (BoxInt_proj_0 (FStar.BV.bv2int @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))))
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

; QUERY ID: (FStar.BV.bvshr', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvshr'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(90,2-90,38)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(89,30-89,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(90,2-90,38)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(90,2-90,38)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(89,42-89,43)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(90,2-90,38)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvshr', 3)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvshr’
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
   ;; def=FStar.BV.fsti(183,0-183,59); use=FStar.BV.fsti(183,0-183,59)
   (and
    ;; def=FStar.BV.fsti(183,0-183,59); use=FStar.BV.fsti(183,0-183,59)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(183,30-183,31)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(183,30-183,31)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(183,30-183,31)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(183,0-183,59); use=FStar.BV.fsti(183,0-183,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Prims.nat)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(183,57-183,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(183,57-183,58)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(183,57-183,58)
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

; QUERY ID: (FStar.BV.bvshr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvshr’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 Prims.nat)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(92,2-92,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(91,48-91,49)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(92,2-92,31)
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

; QUERY ID: (FStar.BV.bvshr, 2)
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
; While typechecking the top-level declaration ‘let bvshr’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(92,2-92,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(91,29-91,30)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(92,2-92,31)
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

; QUERY ID: (FStar.BV.bvshr, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshr_ (Term Term Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
; Equation for FStar.BV.bvshr'
;;; Fact-ids: Name FStar.BV.bvshr'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(89,4-89,10); use=FStar.BV.fst(89,4-89,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvshr_ @x0 @x1 @x2)
     (FStar.BitVector.shift_right_vec @x0 @x1 (FStar.BV.bv2int @x0 @x2)))
    :pattern ((FStar.BV.bvshr_ @x0 @x1 @x2))
    :qid equation_FStar.BV.bvshr_))
  :named equation_FStar.BV.bvshr_))
; Equation for FStar.BitVector.shift_right_vec
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_right_vec @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x2 @x0)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BitVector.zero_vec @x0)
       (let ((@lb4 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
        (ite
         (= @lb4 (BoxBool true))
         @x1
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.zero_vec @x2)
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Subtraction @x0 @x2))))))))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_right_vec))
  :named equation_FStar.BitVector.shift_right_vec))
; haseq for Tm_refine_34425c23b534b8a294f8f063dd9faa4b
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1))))
    :qid haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
; haseq for Tm_refine_c0ec47abc53a2509e744dad22ccf8191
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1))))
    :qid haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
; Lemma: FStar.BitVector.shift_right_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x2)))
     ;; def=FStar.BitVector.fsti(151,21-151,61); use=FStar.BitVector.fsti(151,21-151,61)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_1))
; Lemma: FStar.BitVector.shift_right_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(156,21-156,71); use=FStar.BitVector.fsti(156,21-156,71)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Subtraction @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_2))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
; free var typing
;;; Fact-ids: Name FStar.BV.bvshr'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(89,4-89,10); use=FStar.BV.fst(89,4-89,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvshr_ @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshr_ @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshr_))
  :named typing_FStar.BV.bvshr_))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_right_vec))
  :named typing_FStar.BitVector.shift_right_vec))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5365021c8a5e8587657082f599d5ceee (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fsti(190,11-190,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5365021c8a5e8587657082f599d5ceee))
  :named refinement_kinding_Tm_refine_5365021c8a5e8587657082f599d5ceee))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fsti(190,11-190,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fsti(190,11-190,55)
      (= (FStar.BV.bvshr_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5365021c8a5e8587657082f599d5ceee))
  :named refinement_interpretation_Tm_refine_5365021c8a5e8587657082f599d5ceee))
; haseq for Tm_refine_5365021c8a5e8587657082f599d5ceee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fsti(190,11-190,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5365021c8a5e8587657082f599d5ceee))
  :named haseqTm_refine_5365021c8a5e8587657082f599d5ceee))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(191,5-191,48); use=FStar.BV.fsti(191,5-191,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvshr' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_shr'’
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
   ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
   (and
    ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(187,15-187,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(187,15-187,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(187,15-187,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(188,15-188,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(188,15-188,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(188,15-188,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(189,13-189,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(189,13-189,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(189,13-189,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(190,20-190,21)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(190,20-190,21)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(190,20-190,21)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(185,0-191,48); use=FStar.BV.fsti(185,0-191,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(191,11-191,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(191,20-191,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(191,20-191,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(191,20-191,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(191,11-191,48)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-186,6); use=FStar.BV.fsti(191,11-191,48)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(191,11-191,48)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(191,12-191,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(191,11-191,48)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(191,11-191,48)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(191,11-191,48)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(191,40-191,41)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(191,40-191,41)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(191,40-191,41)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(191,40-191,41)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_shr', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.shift_right (Term Term Term) Term)
; Equation for FStar.UInt.shift_right
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_right @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_right_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_right))
  :named equation_FStar.UInt.shift_right))
; Lemma: FStar.UInt.shift_right_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_right_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(570,17-570,48); use=FStar.UInt.fsti(570,17-570,48)
     (=
      (FStar.UInt.shift_right @x0 @x1 @x2)
      (Prims.op_Division @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_right_value_lemma))
  :named lemma_FStar.UInt.shift_right_value_lemma))
; free var typing
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_right @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_right))
  :named typing_FStar.UInt.shift_right))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5365021c8a5e8587657082f599d5ceee (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5365021c8a5e8587657082f599d5ceee))
  :named refinement_kinding_Tm_refine_5365021c8a5e8587657082f599d5ceee))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fst(93,4-93,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fst(93,4-93,15)
      (= (FStar.BV.bvshr_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5365021c8a5e8587657082f599d5ceee))
  :named refinement_interpretation_Tm_refine_5365021c8a5e8587657082f599d5ceee))
; haseq for Tm_refine_5365021c8a5e8587657082f599d5ceee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(190,11-190,55); use=FStar.BV.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5365021c8a5e8587657082f599d5ceee))
  :named haseqTm_refine_5365021c8a5e8587657082f599d5ceee))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvshr' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.shift_right x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvshr' (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvshr' (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_shr'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_5365021c8a5e8587657082f599d5ceee @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(94,2-94,62)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(191,11-191,48); use=FStar.BV.fst(94,2-94,62)
              (or
               label_2
               ;; def=FStar.BV.fsti(191,11-191,48); use=FStar.BV.fst(94,2-94,62)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.shift_right @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(94,2-94,62)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(94,2-94,19)
             (=
              (FStar.BV.bvshr_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvshr_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(94,2-94,62)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_shr', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_shr'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(94,2-94,62)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(93,17-93,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(94,2-94,62)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(94,2-94,62)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(93,17-93,18)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(94,2-94,62)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(94,2-94,62)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(93,17-93,18)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(94,2-94,62)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(94,2-94,62)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(93,17-93,18)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(94,2-94,62)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_shr', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvshr (Term Term Term) Term)
; Equation for FStar.BV.bvshr
;;; Fact-ids: Name FStar.BV.bvshr; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(91,4-91,9); use=FStar.BV.fst(91,4-91,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvshr @x0 @x1 @x2) (FStar.BV.bvshr_ @x0 @x1 (FStar.BV.int2bv_nat @x0 @x2)))
    :pattern ((FStar.BV.bvshr @x0 @x1 @x2))
    :qid equation_FStar.BV.bvshr))
  :named equation_FStar.BV.bvshr))
; free var typing
;;; Fact-ids: Name FStar.BV.bvshr; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(91,4-91,9); use=FStar.BV.fst(91,4-91,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvshr @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvshr @x0 @x1 @x2))
    :qid typing_FStar.BV.bvshr))
  :named typing_FStar.BV.bvshr))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fsti(198,11-198,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named refinement_kinding_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fsti(198,11-198,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fsti(198,11-198,42)
      (= (FStar.BV.bvshr @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named refinement_interpretation_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
; haseq for Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fsti(198,11-198,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named haseqTm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(199,5-199,48); use=FStar.BV.fsti(199,5-199,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Prims.eqtype).
;                         FStar.BV.bv_t n == any_result ==>
;                         (forall (return_val: Prims.eqtype).
;                             return_val == FStar.BV.bv_t n ==>
;                             FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvshr (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_shr’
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
   ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
   (and
    ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(195,15-195,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(195,15-195,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(195,15-195,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(196,15-196,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(196,15-196,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(196,15-196,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(197,13-197,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(197,13-197,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(197,13-197,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(194,8-199,48)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(198,19-198,20)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(198,19-198,20)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(198,19-198,20)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(194,8-199,48)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.pos)
                        ;; def=FStar.BV.fsti(46,10-194,6); use=FStar.BV.fsti(194,8-199,48)
                        (= @x0 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(194,8-199,48)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.eqtype)
                           ;; def=FStar.BV.fsti(46,20-183,59); use=FStar.BV.fsti(198,12-198,17)
                           (= (FStar.BV.bv_t @x0) @x5))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(194,8-199,48)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.eqtype)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(194,8-199,48)
                              (= @x6 (FStar.BV.bv_t @x0))
                              ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(194,8-199,48)
                              (= (FStar.BV.bv_t @x0) @x6)
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(198,35-198,36)
                              (Valid
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(198,35-198,36)
                               (FStar.UInt.size @x2 @x0)))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(198,35-198,36)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(198,35-198,36)
                              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                            :qid @query.6)))
                         :qid @query.5)))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(193,0-199,48); use=FStar.BV.fsti(193,0-199,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(199,11-199,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(199,20-199,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(199,20-199,21)
         (or
          label_6
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(199,20-199,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(199,11-199,48)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-194,6); use=FStar.BV.fsti(199,11-199,48)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(199,11-199,48)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(199,12-199,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(199,11-199,48)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(199,11-199,48)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(199,11-199,48)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(199,40-199,41)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(199,40-199,41)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(199,40-199,41)
                 (or
                  label_7
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(199,40-199,41)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.10)))
             :qid @query.9)))
          :qid @query.8))))
      :qid @query.7))))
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

; QUERY ID: (FStar.BV.int2bv_shr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fst(95,4-95,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named refinement_kinding_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fst(95,4-95,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fst(95,4-95,14)
      (= (FStar.BV.bvshr @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named refinement_interpretation_Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
; haseq for Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(198,11-198,42); use=FStar.BV.fst(95,4-95,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
  :named haseqTm_refine_1c31963c0ec0e2c09bdeaf2609a55777))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvshr (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.shift_right x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv_nat y == FStar.BV.int2bv y ==>
;         (FStar.UInt.size y n ==> y >= 0) /\
;         (forall (any_result: FStar.UInt.uint_t n).
;             y == any_result ==>
;             (forall (any_result: FStar.BV.bv_t n).
;                 FStar.BV.bvshr (FStar.BV.int2bv x) y == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.BV.bvshr (FStar.BV.int2bv x) y =
;                     FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvshr (FStar.BV.int2bv x) y)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_shr’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_1c31963c0ec0e2c09bdeaf2609a55777 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(96,2-97,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(199,11-199,48); use=FStar.BV.fst(96,2-97,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(199,11-199,48); use=FStar.BV.fst(96,2-97,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.shift_right @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(96,2-97,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(96,2-97,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(96,2-97,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(96,2-97,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(96,2-96,18)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(96,2-96,18)
             (= (FStar.BV.int2bv_nat @x0 @x2) (FStar.BV.int2bv @x0 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(96,2-97,49)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(97,47-97,48)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(97,47-97,48)
               (FStar.UInt.size @x2 @x0))
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(97,47-97,48)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(97,47-97,48)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(96,2-97,49)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.BV.fsti(183,34-183,35); use=FStar.BV.fst(96,2-97,49)
                 (= @x2 @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(96,2-97,49)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.BV.bv_t @x0))
                    ;; def=FStar.BV.fsti(78,33-78,36); use=FStar.BV.fst(96,2-97,49)
                    (= (FStar.BV.bvshr @x0 (FStar.BV.int2bv @x0 @x1) @x2) @x8))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(97,2-97,19)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.unit)
                       ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(97,2-97,19)
                       (=
                        (FStar.BV.bvshr @x0 (FStar.BV.int2bv @x0 @x1) @x2)
                        (FStar.BV.int2bv
                         @x0
                         (FStar.BV.bv2int @x0 (FStar.BV.bvshr @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(97,2-97,19)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(97,2-97,19)
                       (ApplyTT @x5 @x9)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_shr, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: Prims.eqtype).
;                       FStar.BV.bv_t n == any_result ==>
;                       (forall (return_val: Prims.eqtype).
;                           return_val == FStar.BV.bv_t n ==>
;                           FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_shr’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(96,2-97,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(95,16-95,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(96,2-97,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(96,2-97,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(95,16-95,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(96,2-97,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(96,2-97,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(95,16-95,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(96,2-97,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(96,2-97,49)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(96,2-97,49)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(95,16-95,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(96,2-97,49)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(96,2-97,49)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.pos)
                       ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.BV.fst(96,2-97,49)
                       (= @x0 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(96,2-97,49)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.eqtype)
                          ;; def=FStar.BV.fsti(46,20-183,59); use=FStar.BV.fst(96,2-97,49)
                          (= (FStar.BV.bv_t @x0) @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(96,2-97,49)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(96,2-97,49)
                             (= @x6 (FStar.BV.bv_t @x0))
                             ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(96,2-97,49)
                             (= (FStar.BV.bv_t @x0) @x6)
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(96,2-97,49)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(96,2-97,49)
                              (FStar.UInt.size @x2 @x0)))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(95,22-95,23)
                            (or
                             label_5
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(96,2-97,49)
                             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.6)))
                        :qid @query.5)))
                     :qid @query.4))))
                 :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_shr, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvrol'’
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
   ;; def=FStar.BV.fsti(204,0-204,59); use=FStar.BV.fsti(204,0-204,59)
   (and
    ;; def=FStar.BV.fsti(204,0-204,59); use=FStar.BV.fsti(204,0-204,59)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(204,0-204,59); use=FStar.BV.fsti(204,0-204,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(204,30-204,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,30-204,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,30-204,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(204,0-204,59); use=FStar.BV.fsti(204,0-204,59)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(204,42-204,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,42-204,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,42-204,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(204,0-204,59); use=FStar.BV.fsti(204,0-204,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(204,57-204,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,57-204,58)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(204,57-204,58)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvrol', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;   (n > 0 ==> n >= 0) /\ (FStar.UInt.size (FStar.BV.bv2int s) n ==> FStar.BV.bv2int s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvrol'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=FStar.BV.fst(100,13-101,38); use=FStar.BV.fst(100,51-101,38)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(101,2-101,38)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(100,51-100,52)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(101,2-101,38)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(101,25-101,38)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(101,25-101,38)
         (FStar.UInt.size (FStar.BV.bv2int @x0 @x2) @x0))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(101,25-101,38)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(101,25-101,38)
         (>= (BoxInt_proj_0 (FStar.BV.bv2int @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))))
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

; QUERY ID: (FStar.BV.bvrol', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvrol'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(101,2-101,38)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(100,30-100,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(101,2-101,38)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(101,2-101,38)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(100,42-100,43)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(101,2-101,38)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvrol', 3)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvrol’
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
   ;; def=FStar.BV.fsti(207,0-207,59); use=FStar.BV.fsti(207,0-207,59)
   (and
    ;; def=FStar.BV.fsti(207,0-207,59); use=FStar.BV.fsti(207,0-207,59)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(207,30-207,31)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(207,30-207,31)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(207,30-207,31)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(207,0-207,59); use=FStar.BV.fsti(207,0-207,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Prims.nat)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(207,57-207,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(207,57-207,58)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(207,57-207,58)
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

; QUERY ID: (FStar.BV.bvrol, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvrol’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 Prims.nat)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(103,2-103,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(102,47-102,48)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(103,2-103,31)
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

; QUERY ID: (FStar.BV.bvrol, 2)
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
; While typechecking the top-level declaration ‘let bvrol’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(103,2-103,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(102,29-102,30)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(103,2-103,31)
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

; QUERY ID: (FStar.BV.bvrol, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvrol_ (Term Term Term) Term)
(declare-fun FStar.BitVector.rotate_left_vec (Term Term Term) Term)
; Equation for FStar.BV.bvrol'
;;; Fact-ids: Name FStar.BV.bvrol'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(100,4-100,10); use=FStar.BV.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvrol_ @x0 @x1 @x2)
     (FStar.BitVector.rotate_left_vec @x0 @x1 (FStar.BV.bv2int @x0 @x2)))
    :pattern ((FStar.BV.bvrol_ @x0 @x1 @x2))
    :qid equation_FStar.BV.bvrol_))
  :named equation_FStar.BV.bvrol_))
; Equation for FStar.BitVector.rotate_left_vec
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(180,4-180,19); use=FStar.BitVector.fsti(180,4-180,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.rotate_left_vec @x0 @x1 @x2)
     (FStar.Seq.Base.append
      U_zero
      Prims.bool
      (FStar.Seq.Base.slice U_zero Prims.bool @x1 (Prims.op_Modulus @x2 @x0) @x0)
      (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Modulus @x2 @x0))))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.rotate_left_vec))
  :named equation_FStar.BitVector.rotate_left_vec))
; Lemma: FStar.BitVector.rotate_left_vec_full_identity
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec_full_identity; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.BitVector.fsti(201,21-201,47); use=FStar.BitVector.fsti(201,21-201,47)
     (= (FStar.BitVector.rotate_left_vec @x0 @x1 @x0) @x1))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x0))
    :qid lemma_FStar.BitVector.rotate_left_vec_full_identity))
  :named lemma_FStar.BitVector.rotate_left_vec_full_identity))
; Lemma: FStar.BitVector.rotate_left_vec_lemma
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec_lemma; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(191,21-191,77); use=FStar.BitVector.fsti(191,21-191,77)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Modulus (Prims.op_Addition @x3 @x2) @x0))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.rotate_left_vec_lemma))
  :named lemma_FStar.BitVector.rotate_left_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.BV.bvrol'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(100,4-100,10); use=FStar.BV.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvrol_ @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvrol_ @x0 @x1 @x2))
    :qid typing_FStar.BV.bvrol_))
  :named typing_FStar.BV.bvrol_))
; free var typing
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(180,4-180,19); use=FStar.BitVector.fsti(180,4-180,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.rotate_left_vec))
  :named typing_FStar.BitVector.rotate_left_vec))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8f03d13d40839d6fe1b0a970af0df407 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fsti(214,11-214,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named refinement_kinding_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fsti(214,11-214,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fsti(214,11-214,55)
      (= (FStar.BV.bvrol_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named refinement_interpretation_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
; haseq for Tm_refine_8f03d13d40839d6fe1b0a970af0df407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fsti(214,11-214,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named haseqTm_refine_8f03d13d40839d6fe1b0a970af0df407))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(215,5-215,48); use=FStar.BV.fsti(215,5-215,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvrol' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_rol'’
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
   ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
   (and
    ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(211,15-211,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(211,15-211,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(211,15-211,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(212,15-212,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(212,15-212,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(212,15-212,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(213,13-213,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(213,13-213,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(213,13-213,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(214,20-214,21)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(214,20-214,21)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(214,20-214,21)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(209,0-215,48); use=FStar.BV.fsti(209,0-215,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(215,11-215,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(215,20-215,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(215,20-215,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(215,20-215,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(215,11-215,48)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-210,6); use=FStar.BV.fsti(215,11-215,48)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(215,11-215,48)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(215,12-215,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(215,11-215,48)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(215,11-215,48)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(215,11-215,48)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(215,40-215,41)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(215,40-215,41)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(215,40-215,41)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(215,40-215,41)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_rol', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.rotate_left (Term Term Term) Term)
; Equation for FStar.UInt.rotate_left
;;; Fact-ids: Name FStar.UInt.rotate_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(456,4-456,15); use=FStar.UInt.fsti(456,4-456,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.rotate_left @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.rotate_left_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.rotate_left @x0 @x1 @x2))
    :qid equation_FStar.UInt.rotate_left))
  :named equation_FStar.UInt.rotate_left))
; Lemma: FStar.UInt.rotate_left_full_identity
;;; Fact-ids: Name FStar.UInt.rotate_left_full_identity; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(521,8-521,32); use=FStar.UInt.fsti(521,8-521,32)
     (= (FStar.UInt.rotate_left @x0 @x1 @x0) @x1))
    :pattern ((FStar.UInt.rotate_left @x0 @x1 @x0))
    :qid lemma_FStar.UInt.rotate_left_full_identity))
  :named lemma_FStar.UInt.rotate_left_full_identity))
; free var typing
;;; Fact-ids: Name FStar.UInt.rotate_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(456,4-456,15); use=FStar.UInt.fsti(456,4-456,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.rotate_left @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.rotate_left @x0 @x1 @x2))
    :qid typing_FStar.UInt.rotate_left))
  :named typing_FStar.UInt.rotate_left))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8f03d13d40839d6fe1b0a970af0df407 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fst(105,4-105,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named refinement_kinding_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fst(105,4-105,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fst(105,4-105,15)
      (= (FStar.BV.bvrol_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named refinement_interpretation_Tm_refine_8f03d13d40839d6fe1b0a970af0df407))
; haseq for Tm_refine_8f03d13d40839d6fe1b0a970af0df407
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(214,11-214,55); use=FStar.BV.fst(105,4-105,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8f03d13d40839d6fe1b0a970af0df407))
  :named haseqTm_refine_8f03d13d40839d6fe1b0a970af0df407))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvrol' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.rotate_left x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvrol' (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvrol' (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_rol'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_8f03d13d40839d6fe1b0a970af0df407 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(106,2-106,62)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(215,11-215,48); use=FStar.BV.fst(106,2-106,62)
              (or
               label_2
               ;; def=FStar.BV.fsti(215,11-215,48); use=FStar.BV.fst(106,2-106,62)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.rotate_left @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(106,2-106,62)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(106,2-106,19)
             (=
              (FStar.BV.bvrol_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvrol_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(106,2-106,62)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_rol', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_rol'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(106,2-106,62)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(105,17-105,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(106,2-106,62)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(106,2-106,62)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(105,17-105,18)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(106,2-106,62)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(106,2-106,62)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(105,17-105,18)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(106,2-106,62)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(106,2-106,62)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(105,17-105,18)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(106,2-106,62)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_rol', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvrol (Term Term Term) Term)
; Equation for FStar.BV.bvrol
;;; Fact-ids: Name FStar.BV.bvrol; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(102,4-102,9); use=FStar.BV.fst(102,4-102,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvrol @x0 @x1 @x2) (FStar.BV.bvrol_ @x0 @x1 (FStar.BV.int2bv_nat @x0 @x2)))
    :pattern ((FStar.BV.bvrol @x0 @x1 @x2))
    :qid equation_FStar.BV.bvrol))
  :named equation_FStar.BV.bvrol))
; free var typing
;;; Fact-ids: Name FStar.BV.bvrol; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(102,4-102,9); use=FStar.BV.fst(102,4-102,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvrol @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvrol @x0 @x1 @x2))
    :qid typing_FStar.BV.bvrol))
  :named typing_FStar.BV.bvrol))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fsti(222,11-222,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named refinement_kinding_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fsti(222,11-222,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fsti(222,11-222,42)
      (= (FStar.BV.bvrol @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named refinement_interpretation_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
; haseq for Tm_refine_d0709d5519026f6dedcf4fc35e46fb51
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fsti(222,11-222,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named haseqTm_refine_d0709d5519026f6dedcf4fc35e46fb51))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(223,5-223,48); use=FStar.BV.fsti(223,5-223,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Prims.eqtype).
;                         FStar.BV.bv_t n == any_result ==>
;                         (forall (return_val: Prims.eqtype).
;                             return_val == FStar.BV.bv_t n ==>
;                             FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvrol (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_rol’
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
   ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
   (and
    ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(219,15-219,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(219,15-219,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(219,15-219,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(220,15-220,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(220,15-220,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(220,15-220,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(221,13-221,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(221,13-221,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(221,13-221,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(218,8-223,48)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(222,19-222,20)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(222,19-222,20)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(222,19-222,20)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(218,8-223,48)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.pos)
                        ;; def=FStar.BV.fsti(46,10-218,6); use=FStar.BV.fsti(218,8-223,48)
                        (= @x0 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(218,8-223,48)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.eqtype)
                           ;; def=FStar.BV.fsti(46,20-207,59); use=FStar.BV.fsti(222,12-222,17)
                           (= (FStar.BV.bv_t @x0) @x5))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(218,8-223,48)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.eqtype)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(218,8-223,48)
                              (= @x6 (FStar.BV.bv_t @x0))
                              ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(218,8-223,48)
                              (= (FStar.BV.bv_t @x0) @x6)
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(222,35-222,36)
                              (Valid
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(222,35-222,36)
                               (FStar.UInt.size @x2 @x0)))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(222,35-222,36)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(222,35-222,36)
                              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                            :qid @query.6)))
                         :qid @query.5)))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(217,0-223,48); use=FStar.BV.fsti(217,0-223,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(223,11-223,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(223,20-223,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(223,20-223,21)
         (or
          label_6
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(223,20-223,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(223,11-223,48)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-218,6); use=FStar.BV.fsti(223,11-223,48)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(223,11-223,48)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(223,12-223,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(223,11-223,48)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(223,11-223,48)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(223,11-223,48)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(223,40-223,41)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(223,40-223,41)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(223,40-223,41)
                 (or
                  label_7
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(223,40-223,41)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.10)))
             :qid @query.9)))
          :qid @query.8))))
      :qid @query.7))))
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

; QUERY ID: (FStar.BV.int2bv_rol, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fst(107,4-107,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named refinement_kinding_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fst(107,4-107,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fst(107,4-107,14)
      (= (FStar.BV.bvrol @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named refinement_interpretation_Tm_refine_d0709d5519026f6dedcf4fc35e46fb51))
; haseq for Tm_refine_d0709d5519026f6dedcf4fc35e46fb51
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(222,11-222,42); use=FStar.BV.fst(107,4-107,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d0709d5519026f6dedcf4fc35e46fb51))
  :named haseqTm_refine_d0709d5519026f6dedcf4fc35e46fb51))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvrol (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.rotate_left x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv_nat y == FStar.BV.int2bv y ==>
;         (FStar.UInt.size y n ==> y >= 0) /\
;         (forall (any_result: FStar.UInt.uint_t n).
;             y == any_result ==>
;             (forall (any_result: FStar.BV.bv_t n).
;                 FStar.BV.bvrol (FStar.BV.int2bv x) y == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.BV.bvrol (FStar.BV.int2bv x) y =
;                     FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvrol (FStar.BV.int2bv x) y)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_rol’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_d0709d5519026f6dedcf4fc35e46fb51 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(108,2-109,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(223,11-223,48); use=FStar.BV.fst(108,2-109,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(223,11-223,48); use=FStar.BV.fst(108,2-109,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.rotate_left @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(108,2-109,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(108,2-109,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(108,2-109,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(108,2-109,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(108,2-108,18)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(108,2-108,18)
             (= (FStar.BV.int2bv_nat @x0 @x2) (FStar.BV.int2bv @x0 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(108,2-109,49)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(109,47-109,48)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(109,47-109,48)
               (FStar.UInt.size @x2 @x0))
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(109,47-109,48)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(109,47-109,48)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(108,2-109,49)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.BV.fsti(207,34-207,35); use=FStar.BV.fst(108,2-109,49)
                 (= @x2 @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(108,2-109,49)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.BV.bv_t @x0))
                    ;; def=FStar.BV.fsti(78,33-78,36); use=FStar.BV.fst(108,2-109,49)
                    (= (FStar.BV.bvrol @x0 (FStar.BV.int2bv @x0 @x1) @x2) @x8))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(109,2-109,19)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.unit)
                       ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(109,2-109,19)
                       (=
                        (FStar.BV.bvrol @x0 (FStar.BV.int2bv @x0 @x1) @x2)
                        (FStar.BV.int2bv
                         @x0
                         (FStar.BV.bv2int @x0 (FStar.BV.bvrol @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(109,2-109,19)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(109,2-109,19)
                       (ApplyTT @x5 @x9)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_rol, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: Prims.eqtype).
;                       FStar.BV.bv_t n == any_result ==>
;                       (forall (return_val: Prims.eqtype).
;                           return_val == FStar.BV.bv_t n ==>
;                           FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_rol’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(108,2-109,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(107,16-107,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(108,2-109,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(108,2-109,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(107,16-107,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(108,2-109,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(108,2-109,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(107,16-107,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(108,2-109,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(108,2-109,49)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(108,2-109,49)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(107,16-107,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(108,2-109,49)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(108,2-109,49)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.pos)
                       ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.BV.fst(108,2-109,49)
                       (= @x0 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(108,2-109,49)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.eqtype)
                          ;; def=FStar.BV.fsti(46,20-207,59); use=FStar.BV.fst(108,2-109,49)
                          (= (FStar.BV.bv_t @x0) @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(108,2-109,49)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(108,2-109,49)
                             (= @x6 (FStar.BV.bv_t @x0))
                             ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(108,2-109,49)
                             (= (FStar.BV.bv_t @x0) @x6)
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(108,2-109,49)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(108,2-109,49)
                              (FStar.UInt.size @x2 @x0)))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(107,22-107,23)
                            (or
                             label_5
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(108,2-109,49)
                             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.6)))
                        :qid @query.5)))
                     :qid @query.4))))
                 :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_rol, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvror'’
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
   ;; def=FStar.BV.fsti(226,0-226,59); use=FStar.BV.fsti(226,0-226,59)
   (and
    ;; def=FStar.BV.fsti(226,0-226,59); use=FStar.BV.fsti(226,0-226,59)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(226,0-226,59); use=FStar.BV.fsti(226,0-226,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(226,30-226,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,30-226,31)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,30-226,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(226,0-226,59); use=FStar.BV.fsti(226,0-226,59)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(226,42-226,43)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,42-226,43)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,42-226,43)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(226,0-226,59); use=FStar.BV.fsti(226,0-226,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(226,57-226,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,57-226,58)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(226,57-226,58)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvror', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: FStar.BV.bv_t n).
;   (n > 0 ==> n >= 0) /\ (FStar.UInt.size (FStar.BV.bv2int s) n ==> FStar.BV.bv2int s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvror'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=FStar.BV.fst(111,13-112,39); use=FStar.BV.fst(111,51-112,39)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(112,2-112,39)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(111,51-111,52)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(112,2-112,39)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(112,26-112,39)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(112,26-112,39)
         (FStar.UInt.size (FStar.BV.bv2int @x0 @x2) @x0))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(112,26-112,39)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(112,26-112,39)
         (>= (BoxInt_proj_0 (FStar.BV.bv2int @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))))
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

; QUERY ID: (FStar.BV.bvror', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvror'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(112,2-112,39)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(111,30-111,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(112,2-112,39)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(112,2-112,39)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(111,42-111,43)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(112,2-112,39)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvror', 3)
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
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvror’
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
   ;; def=FStar.BV.fsti(229,0-229,59); use=FStar.BV.fsti(229,0-229,59)
   (and
    ;; def=FStar.BV.fsti(229,0-229,59); use=FStar.BV.fsti(229,0-229,59)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(229,30-229,31)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(229,30-229,31)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(229,30-229,31)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.BV.fsti(229,0-229,59); use=FStar.BV.fsti(229,0-229,59)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 Prims.nat)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(229,57-229,58)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(229,57-229,58)
       (or
        label_2
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(229,57-229,58)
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

; QUERY ID: (FStar.BV.bvror, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (s: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvror’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 Prims.nat)
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(114,2-114,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(113,47-113,48)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(114,2-114,31)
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

; QUERY ID: (FStar.BV.bvror, 2)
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
; While typechecking the top-level declaration ‘let bvror’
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
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(114,2-114,31)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(113,29-113,30)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(114,2-114,31)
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

; QUERY ID: (FStar.BV.bvror, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvror_ (Term Term Term) Term)
(declare-fun FStar.BitVector.rotate_right_vec (Term Term Term) Term)
; Equation for FStar.BV.bvror'
;;; Fact-ids: Name FStar.BV.bvror'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(111,4-111,10); use=FStar.BV.fst(111,4-111,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvror_ @x0 @x1 @x2)
     (FStar.BitVector.rotate_right_vec @x0 @x1 (FStar.BV.bv2int @x0 @x2)))
    :pattern ((FStar.BV.bvror_ @x0 @x1 @x2))
    :qid equation_FStar.BV.bvror_))
  :named equation_FStar.BV.bvror_))
; Equation for FStar.BitVector.rotate_right_vec
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(185,4-185,20); use=FStar.BitVector.fsti(185,4-185,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.rotate_right_vec @x0 @x1 @x2)
     (FStar.Seq.Base.append
      U_zero
      Prims.bool
      (FStar.Seq.Base.slice
       U_zero
       Prims.bool
       @x1
       (Prims.op_Subtraction @x0 (Prims.op_Modulus @x2 @x0))
       @x0)
      (FStar.Seq.Base.slice
       U_zero
       Prims.bool
       @x1
       (BoxInt 0)
       (Prims.op_Subtraction @x0 (Prims.op_Modulus @x2 @x0)))))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.rotate_right_vec))
  :named equation_FStar.BitVector.rotate_right_vec))
; Lemma: FStar.BitVector.rotate_right_vec_full_identity
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec_full_identity; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.BitVector.fsti(206,21-206,48); use=FStar.BitVector.fsti(206,21-206,48)
     (= (FStar.BitVector.rotate_right_vec @x0 @x1 @x0) @x1))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x0))
    :qid lemma_FStar.BitVector.rotate_right_vec_full_identity))
  :named lemma_FStar.BitVector.rotate_right_vec_full_identity))
; Lemma: FStar.BitVector.rotate_right_vec_lemma
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec_lemma; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(196,21-196,88); use=FStar.BitVector.fsti(196,21-196,88)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       @x1
       (Prims.op_Modulus
        (Prims.op_Subtraction (Prims.op_Addition @x3 @x0) (Prims.op_Modulus @x2 @x0))
        @x0))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.rotate_right_vec_lemma))
  :named lemma_FStar.BitVector.rotate_right_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.BV.bvror'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(111,4-111,10); use=FStar.BV.fst(111,4-111,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvror_ @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvror_ @x0 @x1 @x2))
    :qid typing_FStar.BV.bvror_))
  :named typing_FStar.BV.bvror_))
; free var typing
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(185,4-185,20); use=FStar.BitVector.fsti(185,4-185,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.rotate_right_vec))
  :named typing_FStar.BitVector.rotate_right_vec))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_51e792b8e879db7e98240f64a3e07689 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fsti(236,11-236,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_51e792b8e879db7e98240f64a3e07689))
  :named refinement_kinding_Tm_refine_51e792b8e879db7e98240f64a3e07689))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fsti(236,11-236,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fsti(236,11-236,55)
      (= (FStar.BV.bvror_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_51e792b8e879db7e98240f64a3e07689))
  :named refinement_interpretation_Tm_refine_51e792b8e879db7e98240f64a3e07689))
; haseq for Tm_refine_51e792b8e879db7e98240f64a3e07689
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fsti(236,11-236,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_51e792b8e879db7e98240f64a3e07689))
  :named haseqTm_refine_51e792b8e879db7e98240f64a3e07689))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(237,5-237,49); use=FStar.BV.fsti(237,5-237,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvror' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_ror'’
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
   ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
   (and
    ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(233,15-233,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(233,15-233,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(233,15-233,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(234,15-234,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(234,15-234,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(234,15-234,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(235,13-235,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(235,13-235,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(235,13-235,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(236,20-236,21)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(236,20-236,21)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(236,20-236,21)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(231,0-237,49); use=FStar.BV.fsti(231,0-237,49)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(237,11-237,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(237,20-237,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(237,20-237,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(237,20-237,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(237,11-237,49)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-232,6); use=FStar.BV.fsti(237,11-237,49)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(237,11-237,49)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(237,12-237,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(237,11-237,49)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(237,11-237,49)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(237,11-237,49)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(237,41-237,42)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(237,41-237,42)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(237,41-237,42)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(237,41-237,42)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_ror', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.rotate_right (Term Term Term) Term)
; Equation for FStar.UInt.rotate_right
;;; Fact-ids: Name FStar.UInt.rotate_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(459,4-459,16); use=FStar.UInt.fsti(459,4-459,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.rotate_right @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.rotate_right_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.rotate_right @x0 @x1 @x2))
    :qid equation_FStar.UInt.rotate_right))
  :named equation_FStar.UInt.rotate_right))
; Lemma: FStar.UInt.rotate_right_full_identity
;;; Fact-ids: Name FStar.UInt.rotate_right_full_identity; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(526,8-526,33); use=FStar.UInt.fsti(526,8-526,33)
     (= (FStar.UInt.rotate_right @x0 @x1 @x0) @x1))
    :pattern ((FStar.UInt.rotate_right @x0 @x1 @x0))
    :qid lemma_FStar.UInt.rotate_right_full_identity))
  :named lemma_FStar.UInt.rotate_right_full_identity))
; free var typing
;;; Fact-ids: Name FStar.UInt.rotate_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(459,4-459,16); use=FStar.UInt.fsti(459,4-459,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.rotate_right @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.rotate_right @x0 @x1 @x2))
    :qid typing_FStar.UInt.rotate_right))
  :named typing_FStar.UInt.rotate_right))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_51e792b8e879db7e98240f64a3e07689 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fst(116,4-116,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_51e792b8e879db7e98240f64a3e07689))
  :named refinement_kinding_Tm_refine_51e792b8e879db7e98240f64a3e07689))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fst(116,4-116,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fst(116,4-116,15)
      (= (FStar.BV.bvror_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_51e792b8e879db7e98240f64a3e07689))
  :named refinement_interpretation_Tm_refine_51e792b8e879db7e98240f64a3e07689))
; haseq for Tm_refine_51e792b8e879db7e98240f64a3e07689
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(236,11-236,55); use=FStar.BV.fst(116,4-116,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_51e792b8e879db7e98240f64a3e07689))
  :named haseqTm_refine_51e792b8e879db7e98240f64a3e07689))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvror' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.rotate_right x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvror' (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvror' (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_ror'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_51e792b8e879db7e98240f64a3e07689 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(117,2-117,62)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(237,11-237,49); use=FStar.BV.fst(117,2-117,62)
              (or
               label_2
               ;; def=FStar.BV.fsti(237,11-237,49); use=FStar.BV.fst(117,2-117,62)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.rotate_right @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(117,2-117,62)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(117,2-117,19)
             (=
              (FStar.BV.bvror_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvror_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(117,2-117,62)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_ror', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_ror'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(117,2-117,62)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(116,17-116,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(117,2-117,62)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(117,2-117,62)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(116,17-116,18)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(117,2-117,62)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(117,2-117,62)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(116,17-116,18)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(117,2-117,62)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(117,2-117,62)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(116,17-116,18)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(117,2-117,62)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_ror', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvror (Term Term Term) Term)
; Equation for FStar.BV.bvror
;;; Fact-ids: Name FStar.BV.bvror; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(113,4-113,9); use=FStar.BV.fst(113,4-113,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.BV.bvror @x0 @x1 @x2) (FStar.BV.bvror_ @x0 @x1 (FStar.BV.int2bv_nat @x0 @x2)))
    :pattern ((FStar.BV.bvror @x0 @x1 @x2))
    :qid equation_FStar.BV.bvror))
  :named equation_FStar.BV.bvror))
; free var typing
;;; Fact-ids: Name FStar.BV.bvror; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(113,4-113,9); use=FStar.BV.fst(113,4-113,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BV.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BV.bvror @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvror @x0 @x1 @x2))
    :qid typing_FStar.BV.bvror))
  :named typing_FStar.BV.bvror))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fsti(244,11-244,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named refinement_kinding_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fsti(244,11-244,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fsti(244,11-244,42)
      (= (FStar.BV.bvror @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named refinement_interpretation_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
; haseq for Tm_refine_19122445f5cdbd7c42cb9534cb9256f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fsti(244,11-244,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named haseqTm_refine_19122445f5cdbd7c42cb9534cb9256f0))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(245,5-245,49); use=FStar.BV.fsti(245,5-245,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Prims.eqtype).
;                         FStar.BV.bv_t n == any_result ==>
;                         (forall (return_val: Prims.eqtype).
;                             return_val == FStar.BV.bv_t n ==>
;                             FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvror (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==>
;                 FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_ror’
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
   ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
   (and
    ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(241,15-241,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(241,15-241,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(241,15-241,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(242,15-242,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(242,15-242,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(242,15-242,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(243,13-243,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(243,13-243,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(243,13-243,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(240,8-245,49)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(244,19-244,20)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(244,19-244,20)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(244,19-244,20)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(240,8-245,49)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 Prims.pos)
                        ;; def=FStar.BV.fsti(46,10-240,6); use=FStar.BV.fsti(240,8-245,49)
                        (= @x0 @x4))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(240,8-245,49)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.eqtype)
                           ;; def=FStar.BV.fsti(46,20-229,59); use=FStar.BV.fsti(244,12-244,17)
                           (= (FStar.BV.bv_t @x0) @x5))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(240,8-245,49)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.eqtype)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(240,8-245,49)
                              (= @x6 (FStar.BV.bv_t @x0))
                              ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(240,8-245,49)
                              (= (FStar.BV.bv_t @x0) @x6)
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(244,35-244,36)
                              (Valid
                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(244,35-244,36)
                               (FStar.UInt.size @x2 @x0)))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(244,35-244,36)
                             (or
                              label_5
                              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(244,35-244,36)
                              (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                            :qid @query.6)))
                         :qid @query.5)))
                      :qid @query.4))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(239,0-245,49); use=FStar.BV.fsti(239,0-245,49)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(245,11-245,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(245,20-245,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(245,20-245,21)
         (or
          label_6
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(245,20-245,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(245,11-245,49)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-240,6); use=FStar.BV.fsti(245,11-245,49)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(245,11-245,49)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(245,12-245,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(245,11-245,49)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(245,11-245,49)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(245,11-245,49)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(245,41-245,42)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(245,41-245,42)
                   (FStar.UInt.size @x2 @x0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(245,41-245,42)
                 (or
                  label_7
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(245,41-245,42)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.10)))
             :qid @query.9)))
          :qid @query.8))))
      :qid @query.7))))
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

; QUERY ID: (FStar.BV.int2bv_ror, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fst(118,4-118,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named refinement_kinding_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fst(118,4-118,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fst(118,4-118,14)
      (= (FStar.BV.bvror @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named refinement_interpretation_Tm_refine_19122445f5cdbd7c42cb9534cb9256f0))
; haseq for Tm_refine_19122445f5cdbd7c42cb9534cb9256f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(244,11-244,42); use=FStar.BV.fst(118,4-118,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_19122445f5cdbd7c42cb9534cb9256f0))
  :named haseqTm_refine_19122445f5cdbd7c42cb9534cb9256f0))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvror (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.rotate_right x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv_nat y == FStar.BV.int2bv y ==>
;         (FStar.UInt.size y n ==> y >= 0) /\
;         (forall (any_result: FStar.UInt.uint_t n).
;             y == any_result ==>
;             (forall (any_result: FStar.BV.bv_t n).
;                 FStar.BV.bvror (FStar.BV.int2bv x) y == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.BV.bvror (FStar.BV.int2bv x) y =
;                     FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvror (FStar.BV.int2bv x) y)) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_ror’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_19122445f5cdbd7c42cb9534cb9256f0 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(119,2-120,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(245,11-245,49); use=FStar.BV.fst(119,2-120,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(245,11-245,49); use=FStar.BV.fst(119,2-120,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.rotate_right @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(119,2-120,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(119,2-120,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(119,2-120,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(119,2-120,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(119,2-119,18)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fst(51,15-51,51); use=FStar.BV.fst(119,2-119,18)
             (= (FStar.BV.int2bv_nat @x0 @x2) (FStar.BV.int2bv @x0 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(119,2-120,49)
            (and
             (implies
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(120,47-120,48)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(120,47-120,48)
               (FStar.UInt.size @x2 @x0))
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(120,47-120,48)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(120,47-120,48)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(119,2-120,49)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.BV.fsti(229,34-229,35); use=FStar.BV.fst(119,2-120,49)
                 (= @x2 @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(119,2-120,49)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.BV.bv_t @x0))
                    ;; def=FStar.BV.fsti(78,33-78,36); use=FStar.BV.fst(119,2-120,49)
                    (= (FStar.BV.bvror @x0 (FStar.BV.int2bv @x0 @x1) @x2) @x8))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(120,2-120,19)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.unit)
                       ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(120,2-120,19)
                       (=
                        (FStar.BV.bvror @x0 (FStar.BV.int2bv @x0 @x1) @x2)
                        (FStar.BV.int2bv
                         @x0
                         (FStar.BV.bv2int @x0 (FStar.BV.bvror @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(120,2-120,19)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(120,2-120,19)
                       (ApplyTT @x5 @x9)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_ror, 2)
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
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: Prims.eqtype).
;                       FStar.BV.bv_t n == any_result ==>
;                       (forall (return_val: Prims.eqtype).
;                           return_val == FStar.BV.bv_t n ==>
;                           FStar.BV.bv_t n == return_val ==> FStar.UInt.size y n ==> y >= 0))))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_ror’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(119,2-120,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(118,16-118,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(119,2-120,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(119,2-120,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(118,16-118,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(119,2-120,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(119,2-120,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(118,16-118,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(119,2-120,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(119,2-120,49)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(119,2-120,49)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(118,16-118,17)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(119,2-120,49)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(119,2-120,49)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.pos)
                       ;; def=FStar.BV.fsti(46,10-46,11); use=FStar.BV.fst(119,2-120,49)
                       (= @x0 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fst(119,2-120,49)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.eqtype)
                          ;; def=FStar.BV.fsti(46,20-229,59); use=FStar.BV.fst(119,2-120,49)
                          (= (FStar.BV.bv_t @x0) @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fst(119,2-120,49)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fst(119,2-120,49)
                             (= @x6 (FStar.BV.bv_t @x0))
                             ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fst(119,2-120,49)
                             (= (FStar.BV.bv_t @x0) @x6)
                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(119,2-120,49)
                             (Valid
                              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(119,2-120,49)
                              (FStar.UInt.size @x2 @x0)))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(118,22-118,23)
                            (or
                             label_5
                             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(119,2-120,49)
                             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.6)))
                        :qid @query.5)))
                     :qid @query.4))))
                 :qid @query.3))))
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

; QUERY ID: (FStar.BV.int2bv_ror, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos). (* - Could not prove post-condition *) FStar.UInt.size 0 n
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bv_zero’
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
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(249,27-249,28)
      (or
       label_1
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(249,27-249,28)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fsti(249,27-249,28)
        (FStar.UInt.size (BoxInt 0) @x0))))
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

; QUERY ID: (FStar.BV.bv_zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvult’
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
   ;; def=FStar.BV.fsti(252,0-252,46); use=FStar.BV.fsti(252,0-252,46)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.BV.fsti(252,0-252,46); use=FStar.BV.fsti(252,0-252,46)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(252,31-252,32)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(252,31-252,32)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(252,31-252,32)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.BV.fsti(252,0-252,46); use=FStar.BV.fsti(252,0-252,46)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(252,31-252,32)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(252,31-252,32)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(252,31-252,32)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvult, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvult’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(124,19-124,48)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(124,11-124,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(124,19-124,48)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(124,19-124,48)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(124,11-124,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(124,19-124,48)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvult, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_lemma_ult_1’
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
   ;; def=FStar.BV.fsti(254,0-255,77); use=FStar.BV.fsti(254,0-255,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.BV.fsti(254,0-255,77); use=FStar.BV.fsti(254,0-255,77)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(254,46-254,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(254,46-254,47)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(254,46-254,47)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.BV.fsti(254,0-255,77); use=FStar.BV.fsti(254,0-255,77)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(254,46-254,47)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(254,46-254,47)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(254,46-254,47)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvult (Term Term Term) Term)
; Equation for FStar.BV.bvult
;;; Fact-ids: Name FStar.BV.bvult; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(124,4-124,9); use=FStar.BV.fst(124,4-124,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvult @x0 @x1 @x2)
     (Prims.op_LessThan (FStar.BV.bv2int @x0 @x1) (FStar.BV.bv2int @x0 @x2)))
    :pattern ((FStar.BV.bvult @x0 @x1 @x2))
    :qid equation_FStar.BV.bvult))
  :named equation_FStar.BV.bvult))
; free var typing
;;; Fact-ids: Name FStar.BV.bvult; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(124,4-124,9); use=FStar.BV.fst(124,4-124,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvult @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.BV.bvult @x0 @x1 @x2))
    :qid typing_FStar.BV.bvult))
  :named typing_FStar.BV.bvult))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     a < b /\
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         a = FStar.BV.bv2int (FStar.BV.int2bv a) ==>
;         (forall (pure_result: Prims.unit). b = FStar.BV.bv2int (FStar.BV.int2bv b) ==> p pure_result
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_lemma_ult_1’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.BV.fsti(255,22-255,27); use=FStar.BV.fst(127,2-128,24)
          (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(127,2-128,24)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.BV.fsti(255,38-255,76); use=FStar.BV.fst(127,2-128,24)
              (or
               label_2
               ;; def=FStar.BV.fsti(255,38-255,76); use=FStar.BV.fst(127,2-128,24)
               (BoxBool_proj_0
                (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(127,2-128,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(127,2-128,24)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(127,2-128,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(127,2-128,24)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(127,2-127,19)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(127,2-127,19)
             (= @x1 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x1))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(128,2-128,19)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(128,2-128,19)
                (= @x2 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x2))))
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(128,2-128,19)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(128,2-128,19)
                (ApplyTT @x3 @x5)))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_lemma_ult_1’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(127,2-128,24)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(126,24-126,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(127,2-128,24)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(127,2-128,24)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(126,24-126,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(127,2-128,24)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_1, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_lemma_ult_2’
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
   ;; def=FStar.BV.fsti(257,0-258,77); use=FStar.BV.fsti(257,0-258,77)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.BV.fsti(257,0-258,77); use=FStar.BV.fsti(257,0-258,77)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(257,46-257,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(257,46-257,47)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(257,46-257,47)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.BV.fsti(257,0-258,77); use=FStar.BV.fsti(257,0-258,77)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(257,46-257,47)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(257,46-257,47)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(257,46-257,47)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.BV.bvult (FStar.BV.int2bv a) (FStar.BV.int2bv b) /\
;     (forall (pure_result: Prims.unit). a < b ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         a = FStar.BV.bv2int (FStar.BV.int2bv a) ==>
;         (forall (pure_result: Prims.unit). b = FStar.BV.bv2int (FStar.BV.int2bv b) ==> p pure_result
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_lemma_ult_2’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.BV.fsti(258,22-258,60); use=FStar.BV.fst(131,2-132,24)
          (BoxBool_proj_0 (FStar.BV.bvult @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(131,2-132,24)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.BV.fsti(258,71-258,76); use=FStar.BV.fst(131,2-132,24)
              (or
               label_2
               ;; def=FStar.BV.fsti(258,71-258,76); use=FStar.BV.fst(131,2-132,24)
               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(131,2-132,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(131,2-132,24)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(131,2-132,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(131,2-132,24)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(131,2-131,19)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(131,2-131,19)
             (= @x1 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x1))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(132,2-132,19)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.BV.fsti(83,15-83,46); use=FStar.BV.fst(132,2-132,19)
                (= @x2 (FStar.BV.bv2int @x0 (FStar.BV.int2bv @x0 @x2))))
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(132,2-132,19)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(132,2-132,19)
                (ApplyTT @x3 @x5)))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_lemma_ult_2’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(131,2-132,24)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(130,24-130,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(131,2-132,24)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(131,2-132,24)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(130,24-130,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(131,2-132,24)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.int2bv_lemma_ult_2, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvadd’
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
   ;; def=FStar.BV.fsti(261,0-261,48); use=FStar.BV.fsti(261,0-261,48)
   (and
    ;; def=FStar.BV.fsti(261,0-261,48); use=FStar.BV.fsti(261,0-261,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(261,0-261,48); use=FStar.BV.fsti(261,0-261,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(261,31-261,32)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,31-261,32)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,31-261,32)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(261,0-261,48); use=FStar.BV.fsti(261,0-261,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(261,31-261,32)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,31-261,32)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,31-261,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(261,0-261,48); use=FStar.BV.fsti(261,0-261,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(261,46-261,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,46-261,47)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(261,46-261,47)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvadd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvadd’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(136,34-136,35)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(136,34-136,35)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(136,34-136,35)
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

; QUERY ID: (FStar.BV.bvadd, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvadd’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(136,4-136,53)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(135,11-135,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(136,4-136,53)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(136,4-136,53)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(135,11-135,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(136,4-136,53)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvadd, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvadd (Term Term Term) Term)
(declare-fun FStar.UInt.add_mod (Term Term Term) Term)
; Equation for FStar.BV.bvadd
;;; Fact-ids: Name FStar.BV.bvadd; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(135,4-135,9); use=FStar.BV.fst(135,4-135,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvadd @x0 @x1 @x2)
     (FStar.BV.int2bv
      @x0
      (FStar.UInt.add_mod @x0 (FStar.BV.bv2int @x0 @x1) (FStar.BV.bv2int @x0 @x2))))
    :pattern ((FStar.BV.bvadd @x0 @x1 @x2))
    :qid equation_FStar.BV.bvadd))
  :named equation_FStar.BV.bvadd))
; Equation for FStar.UInt.add_mod
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.add_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.add_mod))
  :named equation_FStar.UInt.add_mod))
; free var typing
;;; Fact-ids: Name FStar.BV.bvadd; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(135,4-135,9); use=FStar.BV.fst(135,4-135,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvadd @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvadd @x0 @x1 @x2))
    :qid typing_FStar.BV.bvadd))
  :named typing_FStar.BV.bvadd))
; free var typing
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.add_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.add_mod))
  :named typing_FStar.UInt.add_mod))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_23ec507c991948a45284c105c11c2135 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fsti(268,11-268,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23ec507c991948a45284c105c11c2135))
  :named refinement_kinding_Tm_refine_23ec507c991948a45284c105c11c2135))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fsti(268,11-268,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23ec507c991948a45284c105c11c2135 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fsti(268,11-268,54)
      (= (FStar.BV.bvadd @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23ec507c991948a45284c105c11c2135 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_23ec507c991948a45284c105c11c2135))
  :named refinement_interpretation_Tm_refine_23ec507c991948a45284c105c11c2135))
; haseq for Tm_refine_23ec507c991948a45284c105c11c2135
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fsti(268,11-268,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_23ec507c991948a45284c105c11c2135))
  :named haseqTm_refine_23ec507c991948a45284c105c11c2135))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(269,5-269,44); use=FStar.BV.fsti(269,5-269,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvadd (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==> FStar.BV.bv_t n == return_val ==> n > 0 ==> n >= 0
;             ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_add’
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
   ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
   (and
    ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(265,15-265,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(265,15-265,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(265,15-265,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(266,15-266,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(266,15-266,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(266,15-266,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(267,13-267,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(267,13-267,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(267,13-267,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(268,19-268,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(268,19-268,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(268,19-268,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(263,0-269,44); use=FStar.BV.fsti(263,0-269,44)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(269,11-269,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(269,20-269,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(269,20-269,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(269,20-269,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(269,11-269,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-264,6); use=FStar.BV.fsti(269,11-269,44)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(269,11-269,44)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(269,12-269,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(269,11-269,44)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(269,11-269,44)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(269,11-269,44)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(269,32-269,33)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(269,32-269,33)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(269,32-269,33)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_23ec507c991948a45284c105c11c2135 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fst(137,4-137,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23ec507c991948a45284c105c11c2135))
  :named refinement_kinding_Tm_refine_23ec507c991948a45284c105c11c2135))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fst(137,4-137,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23ec507c991948a45284c105c11c2135 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fst(137,4-137,14)
      (= (FStar.BV.bvadd @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23ec507c991948a45284c105c11c2135 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_23ec507c991948a45284c105c11c2135))
  :named refinement_interpretation_Tm_refine_23ec507c991948a45284c105c11c2135))
; haseq for Tm_refine_23ec507c991948a45284c105c11c2135
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(268,11-268,54); use=FStar.BV.fst(137,4-137,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_23ec507c991948a45284c105c11c2135))
  :named haseqTm_refine_23ec507c991948a45284c105c11c2135))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvadd (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.add_mod x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvadd (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvadd (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_add’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_23ec507c991948a45284c105c11c2135 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(138,2-138,61)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(269,11-269,44); use=FStar.BV.fst(138,2-138,61)
              (or
               label_2
               ;; def=FStar.BV.fsti(269,11-269,44); use=FStar.BV.fst(138,2-138,61)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.add_mod @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(138,2-138,61)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(138,2-138,19)
             (=
              (FStar.BV.bvadd @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvadd @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(138,2-138,61)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_add, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_add’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(138,2-138,61)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(137,16-137,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(138,2-138,61)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(138,2-138,61)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(137,16-137,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(138,2-138,61)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(138,2-138,61)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(137,16-137,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(138,2-138,61)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(138,2-138,61)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(137,16-137,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(138,2-138,61)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_add, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvsub’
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
   ;; def=FStar.BV.fsti(272,0-272,48); use=FStar.BV.fsti(272,0-272,48)
   (and
    ;; def=FStar.BV.fsti(272,0-272,48); use=FStar.BV.fsti(272,0-272,48)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(272,0-272,48); use=FStar.BV.fsti(272,0-272,48)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(272,31-272,32)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,31-272,32)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,31-272,32)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(272,0-272,48); use=FStar.BV.fsti(272,0-272,48)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(272,31-272,32)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,31-272,32)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,31-272,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(272,0-272,48); use=FStar.BV.fsti(272,0-272,48)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(272,46-272,47)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,46-272,47)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(272,46-272,47)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvsub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvsub’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(141,34-141,35)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(141,34-141,35)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(141,34-141,35)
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

; QUERY ID: (FStar.BV.bvsub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvsub’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(141,4-141,53)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(140,11-140,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(141,4-141,53)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(141,4-141,53)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(140,11-140,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(141,4-141,53)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvsub, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvsub (Term Term Term) Term)
(declare-fun FStar.UInt.sub_mod (Term Term Term) Term)
; Equation for FStar.BV.bvsub
;;; Fact-ids: Name FStar.BV.bvsub; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(140,4-140,9); use=FStar.BV.fst(140,4-140,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvsub @x0 @x1 @x2)
     (FStar.BV.int2bv
      @x0
      (FStar.UInt.sub_mod @x0 (FStar.BV.bv2int @x0 @x1) (FStar.BV.bv2int @x0 @x2))))
    :pattern ((FStar.BV.bvsub @x0 @x1 @x2))
    :qid equation_FStar.BV.bvsub))
  :named equation_FStar.BV.bvsub))
; Equation for FStar.UInt.sub_mod
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.sub_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.sub_mod))
  :named equation_FStar.UInt.sub_mod))
; free var typing
;;; Fact-ids: Name FStar.BV.bvsub; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(140,4-140,9); use=FStar.BV.fst(140,4-140,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvsub @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvsub @x0 @x1 @x2))
    :qid typing_FStar.BV.bvsub))
  :named typing_FStar.BV.bvsub))
; free var typing
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.sub_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.sub_mod))
  :named typing_FStar.UInt.sub_mod))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_845ca0fce20df382c434dd93d3f109a2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fsti(279,11-279,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named refinement_kinding_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fsti(279,11-279,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fsti(279,11-279,54)
      (= (FStar.BV.bvsub @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named refinement_interpretation_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
; haseq for Tm_refine_845ca0fce20df382c434dd93d3f109a2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fsti(279,11-279,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named haseqTm_refine_845ca0fce20df382c434dd93d3f109a2))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(280,5-280,44); use=FStar.BV.fsti(280,5-280,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvsub (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==> FStar.BV.bv_t n == return_val ==> n > 0 ==> n >= 0
;             ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_sub’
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
   ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
   (and
    ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(276,15-276,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(276,15-276,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(276,15-276,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(277,15-277,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(277,15-277,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(277,15-277,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(278,13-278,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(278,13-278,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(278,13-278,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(279,19-279,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(279,19-279,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(279,19-279,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(274,0-280,44); use=FStar.BV.fsti(274,0-280,44)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(280,11-280,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(280,20-280,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(280,20-280,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(280,20-280,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(280,11-280,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-275,6); use=FStar.BV.fsti(280,11-280,44)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(280,11-280,44)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(280,12-280,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(280,11-280,44)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(280,11-280,44)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(280,11-280,44)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(280,32-280,33)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(280,32-280,33)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(280,32-280,33)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_sub, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_845ca0fce20df382c434dd93d3f109a2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fst(142,4-142,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named refinement_kinding_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fst(142,4-142,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fst(142,4-142,14)
      (= (FStar.BV.bvsub @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named refinement_interpretation_Tm_refine_845ca0fce20df382c434dd93d3f109a2))
; haseq for Tm_refine_845ca0fce20df382c434dd93d3f109a2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(279,11-279,54); use=FStar.BV.fst(142,4-142,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_845ca0fce20df382c434dd93d3f109a2))
  :named haseqTm_refine_845ca0fce20df382c434dd93d3f109a2))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvsub (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.sub_mod x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvsub (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvsub (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_sub’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_845ca0fce20df382c434dd93d3f109a2 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(143,2-143,61)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(280,11-280,44); use=FStar.BV.fst(143,2-143,61)
              (or
               label_2
               ;; def=FStar.BV.fsti(280,11-280,44); use=FStar.BV.fst(143,2-143,61)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.sub_mod @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(143,2-143,61)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(143,2-143,19)
             (=
              (FStar.BV.bvsub @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvsub @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(143,2-143,61)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_sub, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_sub’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(143,2-143,61)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(142,16-142,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(143,2-143,61)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(143,2-143,61)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(142,16-142,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(143,2-143,61)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(143,2-143,61)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(142,16-142,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(143,2-143,61)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(143,2-143,61)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(142,16-142,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(143,2-143,61)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_sub, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvdiv’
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
   ;; def=FStar.BV.fsti(283,0-283,69); use=FStar.BV.fsti(283,0-283,69)
   (and
    ;; def=FStar.BV.fsti(283,0-283,69); use=FStar.BV.fsti(283,0-283,69)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(283,0-283,69); use=FStar.BV.fsti(283,0-283,69)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(283,29-283,30)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,29-283,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,29-283,30)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(283,0-283,69); use=FStar.BV.fsti(283,0-283,69)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(283,43-283,44)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,43-283,44)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,43-283,44)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(283,0-283,69); use=FStar.BV.fsti(283,0-283,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(283,67-283,68)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,67-283,68)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(283,67-283,68)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvdiv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvdiv’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(146,4-146,41)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(145,11-145,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(146,4-146,41)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(146,4-146,41)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(145,11-145,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(146,4-146,41)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvdiv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvdiv (Term Term Term) Term)
(declare-fun FStar.UInt.udiv (Term Term Term) Term)
(declare-fun Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 (Term Term Term) Term)
; Equation for FStar.BV.bvdiv
;;; Fact-ids: Name FStar.BV.bvdiv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(145,4-145,9); use=FStar.BV.fst(145,4-145,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvdiv @x0 @x1 @x2)
     (FStar.BV.int2bv @x0 (FStar.UInt.udiv @x0 (FStar.BV.bv2int @x0 @x1) @x2)))
    :pattern ((FStar.BV.bvdiv @x0 @x1 @x2))
    :qid equation_FStar.BV.bvdiv))
  :named equation_FStar.BV.bvdiv))
; Equation for FStar.UInt.udiv
;;; Fact-ids: Name FStar.UInt.udiv; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(155,4-155,8); use=FStar.UInt.fsti(155,4-155,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.udiv @x0 @x1 @x2) (Prims.op_Division @x1 @x2))
    :pattern ((FStar.UInt.udiv @x0 @x1 @x2))
    :qid equation_FStar.UInt.udiv))
  :named equation_FStar.UInt.udiv))
; haseq for Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2))))
    :qid haseqTm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named haseqTm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x4))
      ;; def=FStar.UInt.fsti(144,21-144,41); use=FStar.UInt.fsti(144,21-144,41)
      (implies
       ;; def=FStar.UInt.fsti(144,21-144,27); use=FStar.UInt.fsti(144,21-144,27)
       (not (= @x2 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(144,32-144,41); use=FStar.UInt.fsti(144,32-144,41)
       (= (Prims.op_Division @x3 @x2) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named refinement_interpretation_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,58-142,68); use=FStar.UInt.fsti(142,58-142,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
  :named refinement_kinding_Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32))
; free var typing
;;; Fact-ids: Name FStar.BV.bvdiv; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(145,4-145,9); use=FStar.BV.fst(145,4-145,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.BV.bvdiv @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvdiv @x0 @x1 @x2))
    :qid typing_FStar.BV.bvdiv))
  :named typing_FStar.BV.bvdiv))
; free var typing
;;; Fact-ids: Name FStar.UInt.udiv; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(155,4-155,8); use=FStar.UInt.fsti(155,4-155,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.udiv @x0 @x1 @x2) (Tm_refine_d7fd207afdfd1ce07e16e5ffca9cae32 @x2 @x1 @x0)))
    :pattern ((FStar.UInt.udiv @x0 @x1 @x2))
    :qid typing_FStar.UInt.udiv))
  :named typing_FStar.UInt.udiv))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fsti(290,11-290,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named refinement_kinding_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fsti(290,11-290,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fsti(290,11-290,42)
      (= (FStar.BV.bvdiv @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named refinement_interpretation_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
; haseq for Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fsti(290,11-290,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named haseqTm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(291,5-291,41); use=FStar.BV.fsti(291,5-291,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n {y <> 0}).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n {y <> 0})
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvdiv (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_div’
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
   ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
   (and
    ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(287,15-287,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(287,15-287,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(287,15-287,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(288,15-288,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(288,15-288,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(288,15-288,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(289,13-289,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(289,13-289,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(289,13-289,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(290,19-290,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(290,19-290,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(290,19-290,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(285,0-291,41); use=FStar.BV.fsti(285,0-291,41)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(291,20-291,21)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(291,20-291,21)
       (or
        label_5
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(291,20-291,21)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fst(147,4-147,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named refinement_kinding_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fst(147,4-147,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fst(147,4-147,14)
      (= (FStar.BV.bvdiv @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named refinement_interpretation_Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
; haseq for Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(290,11-290,42); use=FStar.BV.fst(147,4-147,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
  :named haseqTm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n {y <> 0})
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvdiv (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.int2bv (FStar.UInt.udiv x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvdiv (FStar.BV.int2bv x) y =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvdiv (FStar.BV.int2bv x) y)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_div’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_0eb59e95c7e7b4b5c1545a6eeb82f86f @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(148,2-148,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(291,11-291,41); use=FStar.BV.fst(148,2-148,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(291,11-291,41); use=FStar.BV.fst(148,2-148,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.udiv @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(148,2-148,49)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(148,2-148,19)
             (=
              (FStar.BV.bvdiv @x0 (FStar.BV.int2bv @x0 @x1) @x2)
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int @x0 (FStar.BV.bvdiv @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(148,2-148,49)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_div, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n {y <> 0}).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_div’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(148,2-148,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(147,16-147,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(148,2-148,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(148,2-148,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(147,16-147,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(148,2-148,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(148,2-148,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(147,16-147,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(148,2-148,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(148,2-148,49)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(147,16-147,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(148,2-148,49)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_div, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvdiv_unsafe’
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
   ;; def=FStar.BV.fsti(298,0-298,55); use=FStar.BV.fsti(298,0-298,55)
   (and
    ;; def=FStar.BV.fsti(298,0-298,55); use=FStar.BV.fsti(298,0-298,55)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(298,0-298,55); use=FStar.BV.fsti(298,0-298,55)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(298,38-298,39)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,38-298,39)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,38-298,39)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(298,0-298,55); use=FStar.BV.fsti(298,0-298,55)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(298,38-298,39)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,38-298,39)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,38-298,39)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(298,0-298,55); use=FStar.BV.fsti(298,0-298,55)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(298,53-298,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,53-298,54)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(298,53-298,54)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvdiv_unsafe, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (k: Prims.pure_post (FStar.BV.bv_t n)).
;       (forall (x: FStar.BV.bv_t n). {:pattern Prims.guard_free (k x)} k x) ==>
;       (FStar.BV.bv2int b <> 0 == true ==> FStar.BV.bv2int b <> 0) /\
;       (~(FStar.BV.bv2int b <> 0 = true) ==>
;         (forall (b: Prims.bool). FStar.BV.bv2int b <> 0 == b ==> FStar.UInt.size 0 n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvdiv_unsafe’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(150,26-150,82)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(150,26-150,82)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,18-150,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,26-150,82)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.BV.bv_t @x0)))
           ;; def=Prims.fst(368,29-368,90); use=FStar.BV.fst(150,26-150,82)
           (forall ((@x4 Term))
            (! ;; def=Prims.fst(368,86-368,89); use=FStar.BV.fst(150,26-150,82)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BV.fst(150,26-150,82)
              (ApplyTT @x3 @x4))
             :pattern ((ApplyTT @x3 @x4))
             :qid @query.2)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.BV.fst(150,26-150,82)
          (and
           (implies
            ;; def=FStar.BV.fst(150,29-150,44); use=FStar.BV.fst(150,29-150,44)
            (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) (BoxBool true))
            ;; def=FStar.BV.fsti(283,46-283,52); use=FStar.BV.fst(150,58-150,68)
            (or
             label_2
             ;; def=FStar.BV.fsti(283,46-283,52); use=FStar.BV.fst(150,58-150,68)
             (not (= (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.BV.fst(150,26-150,82)
            (not
             ;; def=FStar.BV.fst(150,29-150,44); use=FStar.BV.fst(150,29-150,44)
             (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.BV.fst(150,26-150,82)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.bool)
                ;; def=FStar.BV.fst(150,29-150,82); use=FStar.BV.fst(150,29-150,82)
                (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) @x4))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(150,81-150,82)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(150,81-150,82)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(150,81-150,82)
                 (FStar.UInt.size (BoxInt 0) @x0))))
              :qid @query.3)))))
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

; QUERY ID: (FStar.BV.bvdiv_unsafe, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvdiv_unsafe’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(150,26-150,82)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,18-150,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,26-150,82)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(150,26-150,82)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,18-150,19)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(150,26-150,82)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvdiv_unsafe, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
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
 (! ;; def=FStar.BV.fsti(306,5-306,53); use=FStar.BV.fsti(306,5-306,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.BV.bv_t n)
;     (b: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bv2int b <> 0))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype). FStar.BV.bv_t n == any_result ==> FStar.BV.bv2int b <> 0
;         )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvdiv_unsafe_sound’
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
   ;; def=FStar.BV.fsti(301,0-306,53); use=FStar.BV.fsti(301,0-306,53)
   (and
    ;; def=FStar.BV.fsti(301,0-306,53); use=FStar.BV.fsti(301,0-306,53)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(301,0-306,53); use=FStar.BV.fsti(301,0-306,53)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(303,14-303,15)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(303,14-303,15)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(303,14-303,15)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(301,0-306,53); use=FStar.BV.fsti(301,0-306,53)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(304,14-304,15)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(304,14-304,15)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(304,14-304,15)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(301,0-306,53); use=FStar.BV.fsti(301,0-306,53)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType
         @x3
         (Prims.squash
          (Prims.b2t (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(306,11-306,53)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(306,26-306,27)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(306,26-306,27)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(306,26-306,27)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(306,11-306,53)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-302,6); use=FStar.BV.fsti(306,11-306,53)
            (= @x0 @x5))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(306,11-306,53)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.eqtype)
               ;; def=Prims.fst(556,31-556,32); use=FStar.BV.fsti(306,11-306,53)
               (= (FStar.BV.bv_t @x0) @x6))
              ;; def=FStar.BV.fsti(283,46-283,52); use=FStar.BV.fsti(306,42-306,52)
              (or
               label_4
               ;; def=FStar.BV.fsti(283,46-283,52); use=FStar.BV.fsti(306,42-306,52)
               (not (= (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.bvdiv_unsafe_sound, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvdiv_unsafe (Term Term Term) Term)
; Equation for FStar.BV.bvdiv_unsafe
;;; Fact-ids: Name FStar.BV.bvdiv_unsafe; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(150,4-150,16); use=FStar.BV.fst(150,4-150,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvdiv_unsafe @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0))))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BV.bvdiv @x0 @x1 (FStar.BV.bv2int @x0 @x2))
       (FStar.BV.int2bv @x0 (BoxInt 0)))))
    :pattern ((FStar.BV.bvdiv_unsafe @x0 @x1 @x2))
    :qid equation_FStar.BV.bvdiv_unsafe))
  :named equation_FStar.BV.bvdiv_unsafe))
; free var typing
;;; Fact-ids: Name FStar.BV.bvdiv_unsafe; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(150,4-150,16); use=FStar.BV.fst(150,4-150,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvdiv_unsafe @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvdiv_unsafe @x0 @x1 @x2))
    :qid typing_FStar.BV.bvdiv_unsafe))
  :named typing_FStar.BV.bvdiv_unsafe))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos)
;   (a: FStar.BV.bv_t n)
;   (b: FStar.BV.bv_t n)
;   (b_nonzero_pf: Prims.squash (FStar.BV.bv2int b <> 0)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvdiv_unsafe a b = FStar.BV.bvdiv a (FStar.BV.bv2int b) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvdiv_unsafe_sound’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType
        @x3
        (Prims.squash
         (Prims.b2t (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0))))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(151,47-151,49)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.BV.fsti(306,11-306,53); use=FStar.BV.fst(151,47-151,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(306,11-306,53); use=FStar.BV.fst(151,47-151,49)
               (=
                (FStar.BV.bvdiv_unsafe @x0 @x1 @x2)
                (FStar.BV.bvdiv @x0 @x1 (FStar.BV.bv2int @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(151,47-151,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(151,47-151,49)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(151,47-151,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(151,47-151,49)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.BV.bvdiv_unsafe_sound, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvdiv_unsafe_sound’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(151,47-151,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(151,24-151,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(151,47-151,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(151,47-151,49)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(151,24-151,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(151,47-151,49)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvdiv_unsafe_sound, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvmod’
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
   ;; def=FStar.BV.fsti(310,0-310,69); use=FStar.BV.fsti(310,0-310,69)
   (and
    ;; def=FStar.BV.fsti(310,0-310,69); use=FStar.BV.fsti(310,0-310,69)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(310,0-310,69); use=FStar.BV.fsti(310,0-310,69)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(310,29-310,30)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,29-310,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,29-310,30)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(310,0-310,69); use=FStar.BV.fsti(310,0-310,69)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(310,43-310,44)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,43-310,44)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,43-310,44)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(310,0-310,69); use=FStar.BV.fsti(310,0-310,69)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(310,67-310,68)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,67-310,68)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(310,67-310,68)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.UInt.uint_t n {b <> 0}).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvmod’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(155,22-155,23)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(155,22-155,23)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(155,22-155,23)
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

; QUERY ID: (FStar.BV.bvmod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvmod’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(155,4-155,40)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(154,11-154,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(155,4-155,40)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(155,4-155,40)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(154,11-154,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(155,4-155,40)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmod, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmod (Term Term Term) Term)
(declare-fun FStar.UInt.mod (Term Term Term) Term)
; Equation for FStar.BV.bvmod
;;; Fact-ids: Name FStar.BV.bvmod; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(154,4-154,9); use=FStar.BV.fst(154,4-154,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvmod @x0 @x1 @x2)
     (FStar.BV.int2bv @x0 (FStar.UInt.mod @x0 (FStar.BV.bv2int @x0 @x1) @x2)))
    :pattern ((FStar.BV.bvmod @x0 @x1 @x2))
    :qid equation_FStar.BV.bvmod))
  :named equation_FStar.BV.bvmod))
; Equation for FStar.UInt.mod
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mod @x0 @x1 @x2)
     (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mod))
  :named equation_FStar.UInt.mod))
; free var typing
;;; Fact-ids: Name FStar.BV.bvmod; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(154,4-154,9); use=FStar.BV.fst(154,4-154,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.BV.bvmod @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmod @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmod))
  :named typing_FStar.BV.bvmod))
; free var typing
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mod))
  :named typing_FStar.UInt.mod))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_176e504a78f0a2df42931b9ba8193633 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fsti(317,11-317,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_176e504a78f0a2df42931b9ba8193633))
  :named refinement_kinding_Tm_refine_176e504a78f0a2df42931b9ba8193633))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fsti(317,11-317,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fsti(317,11-317,42)
      (= (FStar.BV.bvmod @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_176e504a78f0a2df42931b9ba8193633))
  :named refinement_interpretation_Tm_refine_176e504a78f0a2df42931b9ba8193633))
; haseq for Tm_refine_176e504a78f0a2df42931b9ba8193633
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fsti(317,11-317,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_176e504a78f0a2df42931b9ba8193633))
  :named haseqTm_refine_176e504a78f0a2df42931b9ba8193633))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(318,5-318,40); use=FStar.BV.fsti(318,5-318,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n {y <> 0}).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n {y <> 0})
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvmod (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==> FStar.BV.bv_t n == return_val ==> n > 0 ==> n >= 0
;             ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_mod’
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
   ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
   (and
    ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(314,15-314,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(314,15-314,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(314,15-314,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(315,15-315,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(315,15-315,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(315,15-315,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
               ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(316,13-316,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(316,13-316,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(316,13-316,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(317,19-317,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(317,19-317,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(317,19-317,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(312,0-318,40); use=FStar.BV.fsti(312,0-318,40)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(318,11-318,40)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(318,20-318,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(318,20-318,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(318,20-318,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(318,11-318,40)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-313,6); use=FStar.BV.fsti(318,11-318,40)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(318,11-318,40)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(318,12-318,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(318,11-318,40)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(318,11-318,40)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(318,11-318,40)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(318,28-318,29)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(318,28-318,29)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(318,28-318,29)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_176e504a78f0a2df42931b9ba8193633 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fst(156,4-156,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_176e504a78f0a2df42931b9ba8193633))
  :named refinement_kinding_Tm_refine_176e504a78f0a2df42931b9ba8193633))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fst(156,4-156,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fst(156,4-156,14)
      (= (FStar.BV.bvmod @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_176e504a78f0a2df42931b9ba8193633))
  :named refinement_interpretation_Tm_refine_176e504a78f0a2df42931b9ba8193633))
; haseq for Tm_refine_176e504a78f0a2df42931b9ba8193633
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(317,11-317,42); use=FStar.BV.fst(156,4-156,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_176e504a78f0a2df42931b9ba8193633))
  :named haseqTm_refine_176e504a78f0a2df42931b9ba8193633))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n {y <> 0})
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvmod (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BV.int2bv (FStar.UInt.mod x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvmod (FStar.BV.int2bv x) y =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvmod (FStar.BV.int2bv x) y)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_mod’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_176e504a78f0a2df42931b9ba8193633 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(157,2-157,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(318,11-318,40); use=FStar.BV.fst(157,2-157,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(318,11-318,40); use=FStar.BV.fst(157,2-157,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.mod @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(157,2-157,49)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(157,2-157,19)
             (=
              (FStar.BV.bvmod @x0 (FStar.BV.int2bv @x0 @x1) @x2)
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int @x0 (FStar.BV.bvmod @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(157,2-157,49)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n {y <> 0}).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_mod’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(157,2-157,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(156,16-156,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(157,2-157,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(157,2-157,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(156,16-156,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(157,2-157,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(157,2-157,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(156,16-156,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(157,2-157,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(157,2-157,49)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(156,16-156,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(157,2-157,49)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_mod, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvmod_unsafe’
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
   ;; def=FStar.BV.fsti(324,0-324,55); use=FStar.BV.fsti(324,0-324,55)
   (and
    ;; def=FStar.BV.fsti(324,0-324,55); use=FStar.BV.fsti(324,0-324,55)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(324,0-324,55); use=FStar.BV.fsti(324,0-324,55)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(324,38-324,39)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,38-324,39)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,38-324,39)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(324,0-324,55); use=FStar.BV.fsti(324,0-324,55)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(324,38-324,39)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,38-324,39)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,38-324,39)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(324,0-324,55); use=FStar.BV.fsti(324,0-324,55)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(324,53-324,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,53-324,54)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(324,53-324,54)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmod_unsafe, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (k: Prims.pure_post (FStar.BV.bv_t n)).
;       (forall (x: FStar.BV.bv_t n). {:pattern Prims.guard_free (k x)} k x) ==>
;       (FStar.BV.bv2int b <> 0 == true ==> FStar.BV.bv2int b <> 0) /\
;       (~(FStar.BV.bv2int b <> 0 = true) ==>
;         (forall (b: Prims.bool). FStar.BV.bv2int b <> 0 == b ==> FStar.UInt.size 0 n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvmod_unsafe’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fst(159,26-159,82)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(159,26-159,82)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,18-159,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,26-159,82)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.BV.bv_t @x0)))
           ;; def=Prims.fst(368,29-368,90); use=FStar.BV.fst(159,26-159,82)
           (forall ((@x4 Term))
            (! ;; def=Prims.fst(368,86-368,89); use=FStar.BV.fst(159,26-159,82)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BV.fst(159,26-159,82)
              (ApplyTT @x3 @x4))
             :pattern ((ApplyTT @x3 @x4))
             :qid @query.2)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.BV.fst(159,26-159,82)
          (and
           (implies
            ;; def=FStar.BV.fst(159,29-159,44); use=FStar.BV.fst(159,29-159,44)
            (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) (BoxBool true))
            ;; def=FStar.BV.fsti(310,46-310,52); use=FStar.BV.fst(159,58-159,68)
            (or
             label_2
             ;; def=FStar.BV.fsti(310,46-310,52); use=FStar.BV.fst(159,58-159,68)
             (not (= (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.BV.fst(159,26-159,82)
            (not
             ;; def=FStar.BV.fst(159,29-159,44); use=FStar.BV.fst(159,29-159,44)
             (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.BV.fst(159,26-159,82)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Prims.bool)
                ;; def=FStar.BV.fst(159,29-159,82); use=FStar.BV.fst(159,29-159,82)
                (= (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)) @x4))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(159,81-159,82)
               (or
                label_3
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(159,81-159,82)
                (Valid
                 ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.BV.fst(159,81-159,82)
                 (FStar.UInt.size (BoxInt 0) @x0))))
              :qid @query.3)))))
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

; QUERY ID: (FStar.BV.bvmod_unsafe, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvmod_unsafe’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(159,26-159,82)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,18-159,19)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,26-159,82)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(159,26-159,82)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,18-159,19)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(159,26-159,82)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmod_unsafe, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
 (! ;; def=FStar.BV.fsti(332,5-332,53); use=FStar.BV.fsti(332,5-332,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.BV.bv_t n)
;     (b: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bv2int b <> 0))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype). FStar.BV.bv_t n == any_result ==> FStar.BV.bv2int b <> 0
;         )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvmod_unsafe_sound’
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
   ;; def=FStar.BV.fsti(327,0-332,53); use=FStar.BV.fsti(327,0-332,53)
   (and
    ;; def=FStar.BV.fsti(327,0-332,53); use=FStar.BV.fsti(327,0-332,53)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(327,0-332,53); use=FStar.BV.fsti(327,0-332,53)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(329,14-329,15)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(329,14-329,15)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(329,14-329,15)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(327,0-332,53); use=FStar.BV.fsti(327,0-332,53)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(330,14-330,15)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(330,14-330,15)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(330,14-330,15)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(327,0-332,53); use=FStar.BV.fsti(327,0-332,53)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        (HasType
         @x3
         (Prims.squash
          (Prims.b2t (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(332,11-332,53)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(332,26-332,27)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(332,26-332,27)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(332,26-332,27)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(332,11-332,53)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-328,6); use=FStar.BV.fsti(332,11-332,53)
            (= @x0 @x5))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(332,11-332,53)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.eqtype)
               ;; def=Prims.fst(556,31-556,32); use=FStar.BV.fsti(332,11-332,53)
               (= (FStar.BV.bv_t @x0) @x6))
              ;; def=FStar.BV.fsti(310,46-310,52); use=FStar.BV.fsti(332,42-332,52)
              (or
               label_4
               ;; def=FStar.BV.fsti(310,46-310,52); use=FStar.BV.fsti(332,42-332,52)
               (not (= (FStar.BV.bv2int @x0 @x2) (BoxInt 0)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.bvmod_unsafe_sound, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmod_unsafe (Term Term Term) Term)
; Equation for FStar.BV.bvmod_unsafe
;;; Fact-ids: Name FStar.BV.bvmod_unsafe; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(159,4-159,16); use=FStar.BV.fst(159,4-159,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvmod_unsafe @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0))))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BV.bvmod @x0 @x1 (FStar.BV.bv2int @x0 @x2))
       (FStar.BV.int2bv @x0 (BoxInt 0)))))
    :pattern ((FStar.BV.bvmod_unsafe @x0 @x1 @x2))
    :qid equation_FStar.BV.bvmod_unsafe))
  :named equation_FStar.BV.bvmod_unsafe))
; free var typing
;;; Fact-ids: Name FStar.BV.bvmod_unsafe; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(159,4-159,16); use=FStar.BV.fst(159,4-159,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvmod_unsafe @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmod_unsafe @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmod_unsafe))
  :named typing_FStar.BV.bvmod_unsafe))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos)
;   (a: FStar.BV.bv_t n)
;   (b: FStar.BV.bv_t n)
;   (b_nonzero_pf: Prims.squash (FStar.BV.bv2int b <> 0)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvmod_unsafe a b = FStar.BV.bvmod a (FStar.BV.bv2int b) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvmod_unsafe_sound’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       (HasType
        @x3
        (Prims.squash
         (Prims.b2t (Prims.op_disEquality Prims.int (FStar.BV.bv2int @x0 @x2) (BoxInt 0))))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(160,47-160,49)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.BV.fsti(332,11-332,53); use=FStar.BV.fst(160,47-160,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(332,11-332,53); use=FStar.BV.fst(160,47-160,49)
               (=
                (FStar.BV.bvmod_unsafe @x0 @x1 @x2)
                (FStar.BV.bvmod @x0 @x1 (FStar.BV.bv2int @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(160,47-160,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(160,47-160,49)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(160,47-160,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(160,47-160,49)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.BV.bvmod_unsafe_sound, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvmod_unsafe_sound’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(160,47-160,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(160,24-160,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(160,47-160,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(160,47-160,49)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(160,24-160,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(160,47-160,49)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmod_unsafe_sound, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.UInt.uint_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvmul’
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
   ;; def=FStar.BV.fsti(335,0-335,60); use=FStar.BV.fsti(335,0-335,60)
   (and
    ;; def=FStar.BV.fsti(335,0-335,60); use=FStar.BV.fsti(335,0-335,60)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(335,0-335,60); use=FStar.BV.fsti(335,0-335,60)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(335,29-335,30)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,29-335,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,29-335,30)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(335,0-335,60); use=FStar.BV.fsti(335,0-335,60)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(335,43-335,44)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,43-335,44)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,43-335,44)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(335,0-335,60); use=FStar.BV.fsti(335,0-335,60)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(335,58-335,59)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,58-335,59)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(335,58-335,59)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmul, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvmul’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(164,24-164,25)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(164,24-164,25)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(164,24-164,25)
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

; QUERY ID: (FStar.BV.bvmul, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvmul’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(164,2-164,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(163,11-163,12)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(164,2-164,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(164,2-164,42)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(163,11-163,12)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(164,2-164,42)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmul, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmul (Term Term Term) Term)
(declare-fun FStar.UInt.mul_mod (Term Term Term) Term)
; Equation for FStar.BV.bvmul
;;; Fact-ids: Name FStar.BV.bvmul; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(163,4-163,9); use=FStar.BV.fst(163,4-163,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvmul @x0 @x1 @x2)
     (FStar.BV.int2bv @x0 (FStar.UInt.mul_mod @x0 (FStar.BV.bv2int @x0 @x1) @x2)))
    :pattern ((FStar.BV.bvmul @x0 @x1 @x2))
    :qid equation_FStar.BV.bvmul))
  :named equation_FStar.BV.bvmul))
; Equation for FStar.UInt.mul_mod
;;; Fact-ids: Name FStar.UInt.mul_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(126,4-126,11); use=FStar.UInt.fsti(126,4-126,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mul_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Star @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.mul_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mul_mod))
  :named equation_FStar.UInt.mul_mod))
; free var typing
;;; Fact-ids: Name FStar.BV.bvmul; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(163,4-163,9); use=FStar.BV.fst(163,4-163,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.BV.bvmul @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmul @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmul))
  :named typing_FStar.BV.bvmul))
; free var typing
;;; Fact-ids: Name FStar.UInt.mul_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(126,4-126,11); use=FStar.UInt.fsti(126,4-126,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.mul_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mul_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mul_mod))
  :named typing_FStar.UInt.mul_mod))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fae15c59a3cac3fea5ae44ae61247805 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fsti(342,11-342,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named refinement_kinding_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fsti(342,11-342,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fsti(342,11-342,42)
      (= (FStar.BV.bvmul @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named refinement_interpretation_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
; haseq for Tm_refine_fae15c59a3cac3fea5ae44ae61247805
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fsti(342,11-342,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named haseqTm_refine_fae15c59a3cac3fea5ae44ae61247805))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(343,5-343,44); use=FStar.BV.fsti(343,5-343,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvmul (FStar.BV.int2bv x) y == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==> FStar.BV.bv_t n == return_val ==> n > 0 ==> n >= 0
;             ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_mul’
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
   ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
   (and
    ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(339,15-339,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(339,15-339,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(339,15-339,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(340,15-340,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(340,15-340,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(340,15-340,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(341,13-341,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(341,13-341,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(341,13-341,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(342,19-342,20)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(342,19-342,20)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(342,19-342,20)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(337,0-343,44); use=FStar.BV.fsti(337,0-343,44)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(343,11-343,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(343,20-343,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(343,20-343,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(343,20-343,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(343,11-343,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-338,6); use=FStar.BV.fsti(343,11-343,44)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(343,11-343,44)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(343,12-343,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(343,11-343,44)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(343,11-343,44)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(343,11-343,44)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(343,32-343,33)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(343,32-343,33)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(343,32-343,33)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_mul, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fae15c59a3cac3fea5ae44ae61247805 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fst(165,4-165,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named refinement_kinding_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fst(165,4-165,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fst(165,4-165,14)
      (= (FStar.BV.bvmul @x2 (FStar.BV.int2bv @x2 @x3) @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named refinement_interpretation_Tm_refine_fae15c59a3cac3fea5ae44ae61247805))
; haseq for Tm_refine_fae15c59a3cac3fea5ae44ae61247805
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(342,11-342,42); use=FStar.BV.fst(165,4-165,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fae15c59a3cac3fea5ae44ae61247805))
  :named haseqTm_refine_fae15c59a3cac3fea5ae44ae61247805))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvmul (FStar.BV.int2bv x) y == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.mul_mod x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvmul (FStar.BV.int2bv x) y =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvmul (FStar.BV.int2bv x) y)) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_mul’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_fae15c59a3cac3fea5ae44ae61247805 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(166,2-166,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(343,11-343,44); use=FStar.BV.fst(166,2-166,49)
              (or
               label_2
               ;; def=FStar.BV.fsti(343,11-343,44); use=FStar.BV.fst(166,2-166,49)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.mul_mod @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(166,2-166,49)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(166,2-166,19)
             (=
              (FStar.BV.bvmul @x0 (FStar.BV.int2bv @x0 @x1) @x2)
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int @x0 (FStar.BV.bvmul @x0 (FStar.BV.int2bv @x0 @x1) @x2)))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(166,2-166,49)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_mul, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_mul’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(166,2-166,49)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(165,16-165,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(166,2-166,49)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(166,2-166,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(165,16-165,17)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(166,2-166,49)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(166,2-166,49)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(165,16-165,17)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(166,2-166,49)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(166,2-166,49)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(165,16-165,17)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(166,2-166,49)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_mul, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BV.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.bvmul'’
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
   ;; def=FStar.BV.fsti(346,0-346,49); use=FStar.BV.fsti(346,0-346,49)
   (and
    ;; def=FStar.BV.fsti(346,0-346,49); use=FStar.BV.fsti(346,0-346,49)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(346,0-346,49); use=FStar.BV.fsti(346,0-346,49)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(346,32-346,33)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,32-346,33)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,32-346,33)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(346,0-346,49); use=FStar.BV.fsti(346,0-346,49)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BV.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(346,32-346,33)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,32-346,33)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,32-346,33)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(346,0-346,49); use=FStar.BV.fsti(346,0-346,49)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BV.bv_t @x0))
        (HasType @x2 (FStar.BV.bv_t @x0))
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(346,47-346,48)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,47-346,48)
       (or
        label_3
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(346,47-346,48)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmul', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.BV.bv_t n) (b: FStar.BV.bv_t n).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bvmul'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.BV.bv_t @x0))
       (HasType @x2 (FStar.BV.bv_t @x0))
       ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(169,24-169,25)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(169,24-169,25)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(169,24-169,25)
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

; QUERY ID: (FStar.BV.bvmul', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.BV.bv_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let bvmul'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(169,2-169,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(168,12-168,13)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(169,2-169,54)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.BV.bv_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(169,2-169,54)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(168,12-168,13)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(169,2-169,54)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.BV.bvmul', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BV.bvmul_ (Term Term Term) Term)
; Equation for FStar.BV.bvmul'
;;; Fact-ids: Name FStar.BV.bvmul'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(168,4-168,10); use=FStar.BV.fst(168,4-168,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BV.bvmul_ @x0 @x1 @x2)
     (FStar.BV.int2bv
      @x0
      (FStar.UInt.mul_mod @x0 (FStar.BV.bv2int @x0 @x1) (FStar.BV.bv2int @x0 @x2))))
    :pattern ((FStar.BV.bvmul_ @x0 @x1 @x2))
    :qid equation_FStar.BV.bvmul_))
  :named equation_FStar.BV.bvmul_))
; free var typing
;;; Fact-ids: Name FStar.BV.bvmul'; Namespace FStar.BV
(assert
 (! ;; def=FStar.BV.fst(168,4-168,10); use=FStar.BV.fst(168,4-168,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BV.bv_t @x0))
      (HasType @x2 (FStar.BV.bv_t @x0)))
     (HasType (FStar.BV.bvmul_ @x0 @x1 @x2) (FStar.BV.bv_t @x0)))
    :pattern ((FStar.BV.bvmul_ @x0 @x1 @x2))
    :qid typing_FStar.BV.bvmul_))
  :named typing_FStar.BV.bvmul_))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fsti(353,11-353,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named refinement_kinding_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fsti(353,11-353,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fsti(353,11-353,55)
      (= (FStar.BV.bvmul_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named refinement_interpretation_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
; haseq for Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fsti(353,11-353,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named haseqTm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(354,5-354,44); use=FStar.BV.fsti(354,5-354,10)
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
;     (n > 0 ==> n >= 0) /\
;     (forall (x: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (y: FStar.UInt.uint_t n).
;             (n > 0 ==> n >= 0) /\
;             (forall (z: FStar.BV.bv_t n).
;                 (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;                 n > 0 ==> n >= 0)))) /\
; (forall (n: Prims.pos)
;     (x: FStar.UInt.uint_t n)
;     (y: FStar.UInt.uint_t n)
;     (z: FStar.BV.bv_t n)
;     (_: Prims.squash (FStar.BV.bvmul' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z))
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Prims.eqtype).
;             FStar.BV.bv_t n == any_result ==>
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.BV.bv_t n ==> FStar.BV.bv_t n == return_val ==> n > 0 ==> n >= 0
;             ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.BV.int2bv_mul'’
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
   ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
   (and
    ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(350,15-350,16)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(350,15-350,16)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(350,15-350,16)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(351,15-351,16)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(351,15-351,16)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(351,15-351,16)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(352,13-352,14)
                 (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(352,13-352,14)
                 (or
                  label_3
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(352,13-352,14)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (FStar.BV.bv_t @x0))
                    ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(353,20-353,21)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(353,20-353,21)
                   (or
                    label_4
                    ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(353,20-353,21)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  :qid @query.3))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.BV.fsti(348,0-354,44); use=FStar.BV.fsti(348,0-354,44)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.BV.bv_t @x0))
        (HasType @x4 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3))
        (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.BV.fsti(354,11-354,44)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(354,20-354,21)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(354,20-354,21)
         (or
          label_5
          ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(354,20-354,21)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(354,11-354,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=FStar.BV.fsti(46,10-349,6); use=FStar.BV.fsti(354,11-354,44)
            (= @x0 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.BV.fsti(354,11-354,44)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 Prims.eqtype)
               ;; def=FStar.BV.fsti(46,20-66,51); use=FStar.BV.fsti(354,12-354,18)
               (= (FStar.BV.bv_t @x0) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.BV.fsti(354,11-354,44)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.BV.fsti(354,11-354,44)
                  (= @x8 (FStar.BV.bv_t @x0))
                  ;; def=Prims.fst(160,31-160,32); use=FStar.BV.fsti(354,11-354,44)
                  (= (FStar.BV.bv_t @x0) @x8)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fsti(354,32-354,33)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(354,32-354,33)
                 (or
                  label_6
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fsti(354,32-354,33)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.7)))
             :qid @query.6)))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.BV.int2bv_mul', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fst(171,4-171,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named refinement_kinding_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fst(171,4-171,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fst(171,4-171,15)
      (= (FStar.BV.bvmul_ @x2 (FStar.BV.int2bv @x2 @x3) (FStar.BV.int2bv @x2 @x4)) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named refinement_interpretation_Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
; haseq for Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BV.fsti(353,11-353,55); use=FStar.BV.fst(171,4-171,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
  :named haseqTm_refine_5c3e2afb503d96d9926f094a47a3e9f2))
; Encoding query formula : forall (n: Prims.pos)
;   (x: FStar.UInt.uint_t n)
;   (y: FStar.UInt.uint_t n)
;   (z: FStar.BV.bv_t n)
;   (pf: Prims.squash (FStar.BV.bvmul' (FStar.BV.int2bv x) (FStar.BV.int2bv y) == z)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BV.int2bv (FStar.UInt.mul_mod x y) == z ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.BV.bvmul' (FStar.BV.int2bv x) (FStar.BV.int2bv y) =
;         FStar.BV.int2bv (FStar.BV.bv2int (FStar.BV.bvmul' (FStar.BV.int2bv x) (FStar.BV.int2bv y))) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int2bv_mul'’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.BV.bv_t @x0))
       (HasType @x4 (Tm_refine_5c3e2afb503d96d9926f094a47a3e9f2 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(172,2-172,62)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.BV.fsti(354,11-354,44); use=FStar.BV.fst(172,2-172,62)
              (or
               label_2
               ;; def=FStar.BV.fsti(354,11-354,44); use=FStar.BV.fst(172,2-172,62)
               (= (FStar.BV.int2bv @x0 (FStar.UInt.mul_mod @x0 @x1 @x2)) @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.BV.fst(172,2-172,62)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.BV.fsti(79,37-79,64); use=FStar.BV.fst(172,2-172,19)
             (=
              (FStar.BV.bvmul_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))
              (FStar.BV.int2bv
               @x0
               (FStar.BV.bv2int
                @x0
                (FStar.BV.bvmul_ @x0 (FStar.BV.int2bv @x0 @x1) (FStar.BV.int2bv @x0 @x2))))))
            ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.BV.fst(172,2-172,62)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.BV.int2bv_mul', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (x: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (y: FStar.UInt.uint_t n).
;           (n > 0 ==> n >= 0) /\
;           (forall (z: FStar.BV.bv_t n).
;               (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;               n > 0 ==> n >= 0)))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let int2bv_mul'’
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
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(172,2-172,62)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(171,17-171,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(172,2-172,62)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(172,2-172,62)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(171,17-171,18)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(172,2-172,62)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (FStar.UInt.uint_t @x0))
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(172,2-172,62)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(171,17-171,18)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(172,2-172,62)
                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (FStar.BV.bv_t @x0))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.BV.fst(172,2-172,62)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(171,17-171,18)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.BV.fst(172,2-172,62)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BV.int2bv_mul', 3)
; STATUS: unsat
